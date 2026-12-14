import Windows

/-! Count the choices an adaptive proof could make. The coefficient
support, the order of its labels, both windows, and the box are charged. -/
namespace TernaryLWE.Extension
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m n N b s a H E : ℕ}

abbrev ChoiceCode (F : Type) (m n s b N : ℕ) :=
  (Fin s → Fin m) × (Fin s → F) × (Fin 3 × Fin N → Fin n) ×
    (Fin b → Fin N) × (Fin b → Fin N)

def labelCode (c : Choice F m n s b N) : ChoiceCode F m n s b N :=
  (c.label,c.coeff,c.box,c.left,c.right)

omit [Fintype F] [DecidableEq F] in
lemma label_inj : Function.Injective (labelCode (F:=F) (m:=m) (n:=n) (s:=s) (b:=b) (N:=N)) := by
  rintro ⟨i,c,h,u,v,w⟩ ⟨j,d,g,x,y,z⟩ eq
  simp only [labelCode,Prod.mk.injEq,Function.Embedding.coe_injective.eq_iff] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  rfl

noncomputable instance : Fintype (Choice F m n s b N) := Fintype.ofInjective labelCode label_inj

omit [DecidableEq F] in
lemma label_count : Fintype.card (Choice F m n s b N) ≤
    m^s * (Fintype.card F^s * (n^(3*N) * (N^b * N^b))) := by
  simpa only [ChoiceCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective (labelCode (F:=F) (m:=m) (n:=n) (s:=s) (b:=b)
      (N:=N)) label_inj

def Rare (s N : ℕ) (A : ArrayM F m n) : Prop :=
  ∃ (d : Fin m → F), (active d).card = s ∧
    ∃ u : Box (Fin n) N, 1024 * count (fun z => cell A d u z ≠ 0) < N^3

omit [Fintype F] in
lemma select_draw (hn : 0 < N) (hb : b ≤ N) {A : ArrayM F m n} (rare : Rare s N A) :
    ∃ c : Choice F m n s b N, sparseDraw (grab c A) := by
  obtain ⟨d,hd,u,h⟩ := rare
  obtain ⟨v,w,small⟩ := subwindow hn hb _ h
  let e := (Finset.equivFinOfCardEq hd).symm
  let l : Fin s ↪ Fin m := ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  have nz (i) : d (l i) ≠ 0 := (Finset.mem_filter.mp (e i).property).2
  have all (i) (hi : i ∉ Set.range l) : d i = 0 := by
    by_contra ne
    obtain ⟨j,eq⟩ := e.surjective ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
    exact hi ⟨j,congrArg Subtype.val eq⟩
  let c : Choice F m n s b N := ⟨l,fun i => d (l i),nz,u,v,w⟩
  refine ⟨c,?_⟩
  unfold sparseDraw entries
  simp only [grab_cell c A d (fun _ => rfl) all]
  exact small

omit [DecidableEq F] in
lemma for_choice (c : Choice F m n s b N)
    (q2 : 2^32 ≤ Fintype.card F) (bs : b^2 ≤ s)
    (room : 4*E+16*s+4 ≤ b*s) (room' : 32*E+64 ≤ N*(b*b)) :
    Fintype.card F^E * count (fun A => sparseDraw (grab c A)) ≤
      Fintype.card (ArrayM F m n) := by
  have le := transfer (grab c) (grab_onto c) sparseDraw
  have limit := subbox_bound q2 bs room room'
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=Draw F s b N))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ le).trans
  rw [← mul_assoc, mul_comm (Fintype.card (ArrayM F m n))]
  exact Nat.mul_le_mul_right _ limit

lemma rare_count (hn : 0 < N) (hb : b ≤ N)
    (q2 : 2^32 ≤ Fintype.card F) (bs : b^2 ≤ s)
    (room : 4*E+16*s+4 ≤ b*s) (room' : 32*E+64 ≤ N*(b*b))
    (cost : (m+1)*n^a*Fintype.card (Choice F m n s b N) ≤ Fintype.card F^E) :
    (m+1)*n^a * count (Rare (F:=F) (m:=m) (n:=n) s N) ≤
      Fintype.card (ArrayM F m n) := by
  let G := fun A (c : Choice F m n s b N) => sparseDraw (grab c A)
  have bd : count (Rare (F:=F) (m:=m) (n:=n) s N) ≤ ∑ A, count (G A) := by
    rw [count_sum]
    apply Finset.sum_le_sum
    intro A _
    split_ifs with h
    · obtain ⟨c,hc⟩ := select_draw hn hb h
      exact Four.positive_count (p:=G A) c hc
    exact Nat.zero_le _
  rw [count_swap] at bd
  have all := Finset.sum_le_card_nsmul (Finset.univ : Finset (Choice F m n s b N))
    _ _ (fun c _ => for_choice c q2 bs room room')
  rw [← Finset.mul_sum,Finset.card_univ,smul_eq_mul] at all
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fintype.card_pos (α:=F)) E)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ bd).trans all)).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ cost

end
end TernaryLWE.Extension
