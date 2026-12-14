import Subbox

/-! Average over cyclic windows on two axes and read the selected
positions out of the original uniformly sampled matrix. -/
namespace TernaryLWE.Extension
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {m n N b s : ℕ}

lemma light (hn : 0 < N) (hb : b ≤ N) (f : Fin N → ℕ) :
    ∃ e : Fin b ↪ Fin N, N * (∑ i, f (e i)) ≤ b * (∑ j, f j) := by
  let : NeZero N := ⟨hn.ne'⟩
  let w (a : Fin N) := (Fin.castLEEmb hb).trans (Equiv.addRight a).toEmbedding
  have eq : ∑ a, ∑ i, f (w a i) = b * ∑ j, f j := by
    rw [Finset.sum_comm]
    have h (i : Fin b) : ∑ a, f (w a i) = ∑ j, f j :=
      Equiv.sum_comp (Equiv.addLeft (Fin.castLEEmb hb i)) f
    simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  by_contra! h
  have bad := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=Fin N))
    (fun a _ => h (w a))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    ← Finset.mul_sum,eq] at bad
  exact lt_irrefl _ bad

lemma subwindow (hn : 0 < N) (hb : b ≤ N)
    (Q : Fin N × Fin N × Fin N → Prop) (few : 1024 * count Q < N^3) :
    ∃ v w : Fin b ↪ Fin N,
      count (fun z : Fin N × Fin b × Fin b => Q (v z.2.1,w z.2.2,z.1)) ≤
        N*(b*b)/1024 := by
  let f := fun i j k => if Q (i,j,k) then 1 else 0
  have eq : count Q = ∑ i, ∑ j, ∑ k, f i j k := by
    simp only [count_sum,Fintype.sum_prod_type,f]
  obtain ⟨v,hv⟩ := light hn hb (fun i => ∑ j, ∑ k, f i j k)
  obtain ⟨w,hw⟩ := light hn hb (fun j => ∑ i, ∑ k, f (v i) j k)
  refine ⟨v,w,?_⟩
  have sub : count (fun z : Fin N × Fin b × Fin b => Q (v z.2.1,w z.2.2,z.1)) =
      ∑ j, ∑ i, ∑ k, f (v i) (w j) k := by
    rw [count_sum,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm (f:=fun (j : Fin b) (i : Fin b) => ∑ k, f (v i) (w j) k)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [sub,Nat.le_div_iff_mul_le (by decide : 0 < 1024)]
  rw [eq] at few
  rw [Finset.sum_comm (f:=fun j i => ∑ k, f (v i) j k)] at hw
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 2)
  calc
    _ = 1024 * N * (N * (∑ j, ∑ i, ∑ k, f (v i) (w j) k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hw
    _ = 1024 * b * (N * (∑ i, ∑ j, ∑ k, f (v i) j k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hv
    _ = b*b*(1024 * ∑ i, ∑ j, ∑ k, f i j k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ few.le
    _ = _ := by ring

structure Choice (F : Type) [Field F] (m n s b N : ℕ) where
  label : Fin s ↪ Fin m
  coeff : Fin s → F
  nz : ∀ i, coeff i ≠ 0
  box : Box (Fin n) N
  left : Fin b ↪ Fin N
  right : Fin b ↪ Fin N

abbrev ArrayM (F : Type) (m n : ℕ) := Fin m → Fin n → F

def grab (c : Choice F m n s b N) :
    ArrayM F m n →+ Draw F s b N where
  toFun A :=
    (fun i => (fun j => A (c.label i) (c.box (0,c.left j)),
               fun j => A (c.label i) (c.box (1,c.right j))),
     fun l i => c.coeff i * A (c.label i) (c.box (2,l)))
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp [mul_add]

lemma grab_onto (c : Choice F m n s b N) : Function.Surjective (grab c) := by
  rintro ⟨p,z⟩
  let first i := Function.extend c.left (p i).1 (fun _ => 0)
  let second i := Function.extend c.right (p i).2 (fun _ => 0)
  let block (i : Fin s) (j : Fin 3 × Fin N) : F :=
    if j.1 = 0 then first i j.2 else if j.1 = 1 then second i j.2 else z j.2 i / c.coeff i
  let row i := Function.extend c.box (block i) (fun _ => 0)
  let A := Function.extend c.label row (fun _ _ => 0)
  refine ⟨A,?_⟩
  have h (i : Fin s) (j) : A (c.label i) (c.box j) = block i j := by
    unfold A row
    rw [c.label.injective.extend_apply,c.box.injective.extend_apply]
  ext i j <;> simp [grab,h,block,first,second,c.left.injective.extend_apply,
    c.right.injective.extend_apply, mul_div_cancel₀ _ (c.nz _)]

lemma grab_cell (c : Choice F m n s b N) (A : ArrayM F m n)
    (d : Fin m → F) (hd : ∀ i, c.coeff i = d (c.label i))
    (all : ∀ i, i ∉ Set.range c.label → d i = 0) (z : Fin N × Fin b × Fin b) :
    flat (p:=(grab c A).1) (slice (grab c A).1 N (grab c A).2) z =
      cell A d c.box (c.left z.2.1,c.right z.2.2,z.1) := by
  simp only [flat,slice,AddMonoidHom.coe_mk,ZeroHom.coe_mk,lin,
    Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    outer,cell,entry]
  apply Fintype.sum_of_injective c.label c.label.injective
  · intro i hi
    simp [all i hi]
  · intro i
    simp [grab,hd]
    ring

end
end TernaryLWE.Extension
