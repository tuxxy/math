import CubicCost

/-! Small collections of sample rows remain independent even if an
adversary erases all but t columns. Count the witness before taking the
union over row sets and retained coordinates. -/
namespace TernaryLWE.Extension
open MvPolynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {m n r t : ℕ}

abbrev Rows (m r : ℕ) := ↥((Finset.univ : Finset (Fin m)).powersetCard r)

def rect (S : Rows m r) (T : Rows n t) (A : Fin m → Fin n → F) :
    S.val → T.val → F := fun i j => A i.val j.val

def dependent (B : Fin m → Fin n → F) (S : Rows m r) (T : Rows n t) :=
  ∃ c : S.val → F, c ≠ 0 ∧ ∀ j : T.val, ∑ i : S.val, c i * rect S T B i j = 0

def bad (r t : ℕ) (A : Fin m → Fin n → F) :=
  ∃ S : Rows m r, ∃ T : Rows n t, dependent A S T

theorem rows_card (S : Rows m r) : Fintype.card ↥S.val = r := by
  rw [Fintype.card_coe]
  exact (Finset.mem_powersetCard.mp S.property).2

theorem rect_onto {B : Fin m → Fin n → F} (S : Rows m r) (T : Rows n t)
    (ok : ¬bad r t B) : Function.Surjective (response (rect S T B)) := by
  let M := Matrix.of (rect S T B)
  intro x
  by_contra miss
  have hx : x ∉ M.mulVecLin.range := fun ⟨y,h⟩ => miss ⟨y,h⟩
  obtain ⟨f,nz,ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let c : S.val → F := fun i => f (unitRow i)
  have lin (y : S.val → F) : f y = ∑ i, c i * y i := by
    conv_lhs => rw [← expand_row y, map_sum]
    simp only [map_smul, smul_eq_mul, c, mul_comm]
  apply ok
  refine ⟨S,T,c,?_,?_⟩
  · intro h
    apply nz
    simp [lin x,h]
  intro j
  have eq : M.mulVecLin (unitRow j) = fun i => rect S T B i j := by
    funext i
    simp [Matrix.mulVec, dotProduct, M, unitRow,Pi.single_apply,mul_ite]
  rw [← lin (fun i => rect S T B i j), ← eq]
  have h : f (M.mulVecLin (unitRow j)) ∈ M.mulVecLin.range.map f :=
    Submodule.mem_map_of_mem ⟨_,rfl⟩
  rwa [ker,Submodule.mem_bot] at h

lemma enlarge {a : Finset (Fin m)} (h : a.card ≤ r) (hr : r ≤ m) :
    ∃ S : Rows m r, a ⊆ S.val := by
  obtain ⟨S,sub,univ,card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ a) h (by simpa using hr)
  exact ⟨⟨S,Finset.mem_powersetCard.mpr ⟨univ,card⟩⟩,sub⟩

theorem local_surj {A : Fin m → Fin n → F} (ok : ¬bad r t A) (hr : r ≤ m)
    (ht : t ≤ n) : LocalSurj A r := by
  obtain ⟨T,_⟩ := enlarge (a:=∅) (by simp) ht
  intro a ha y
  obtain ⟨S,sub⟩ := enlarge ha hr
  let z : S.val → F := fun i => if h : i.val ∈ a then y ⟨i.val,h⟩ else 0
  obtain ⟨x,hx⟩ := rect_onto S T ok z
  refine ⟨fun j => if h : j ∈ T.val then x ⟨j,h⟩ else 0,?_⟩
  funext i
  let i' : S.val := ⟨i.val,sub i.property⟩
  have v : response (rect S T A) x i' = y i := by
    rw [hx]; simp [z,i',i.property]
  rw [← v]
  unfold response
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro j hj
    have ne : j ∉ T.val := fun h => hj ⟨⟨j,h⟩,rfl⟩
    simp [ne]
  · intro j
    simp [rect,i',j.property]

theorem many_active [DecidableEq F] {A : Fin m → Fin n → F} (ok : ¬bad r t A)
    (hr : r ≤ m) (pos : 1 ≤ r) (ht : t ≤ n) (i : Fin m) :
    n-t < (active (A i)).card := by
  by_contra! h
  have le : t ≤ ((Finset.univ : Finset (Fin n)) \ active (A i)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨T,hT,ct⟩ := Finset.exists_subset_card_eq le
  let U : Rows n t := ⟨T,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ct⟩⟩
  obtain ⟨S,sub⟩ := enlarge (a:={i}) (by simpa using pos) hr
  let ii : S.val := ⟨i,sub (by simp)⟩
  obtain ⟨x,hx⟩ := rect_onto S U ok (fun _ => 1)
  have z : response (rect S U A) x ii = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj := (Finset.mem_sdiff.mp (hT j.property)).2
    have hz : A i j.val = 0 := by simpa [active] using hj
    simp [rect,ii,hz]
  rw [hx] at z
  exact one_ne_zero z

variable [Fintype F]

theorem fixed_bad (S : Rows m r) (T : Rows n t) :
    count (fun B : Fin m → Fin n → F => dependent B S T) * Fintype.card F^t ≤
    Fintype.card F^r * Fintype.card (Fin m → Fin n → F) := by
  let D := {B : Fin m → Fin n → F // dependent B S T}
  let Vec := {c : S.val → F // c ≠ 0}
  choose c hn hz using fun B : D => B.property
  let v : D → Vec := fun B => ⟨c B,hn B⟩
  choose i hi using fun w : Vec => Function.ne_iff.mp w.property
  let lift (w : Vec) (y : T.val → F) : Fin m → Fin n → F :=
    fun a b => if a = (i w).val then
      if h : b ∈ T.val then y ⟨b,h⟩ / w.val (i w) else 0 else 0
  let code := fun a : D × (T.val → F) =>
    (v a.1, a.1.val + lift (v a.1) a.2)
  let get := fun a : Vec × (Fin m → Fin n → F) => fun j : T.val =>
    ∑ k : S.val, a.1.val k * rect S T a.2 k j
  have inv (a : D × (T.val → F)) : get (code a) = a.2 := by
    funext j
    let w := v a.1
    change ∑ k : S.val, c a.1 k * (rect S T a.1.val k j +
      lift w a.2 k.val j.val) = a.2 j
    simp only [mul_add,Finset.sum_add_distrib,hz a.1 j, zero_add]
    rw [Finset.sum_eq_single (i w)]
    · change w.val (i w) * lift w a.2 (i w).val j.val = _
      simp [lift,j.property, mul_div_cancel₀ _ (hi w)]
    · intro k _ h
      have ne : k.val ≠ (i w).val := fun e => h (Subtype.ext e)
      simp [lift,ne]
    · simp
  have inj : Function.Injective code := by
    intro x y he
    have e : x.2 = y.2 := by rw [← inv x,← inv y,he]
    have w : v x.1 = v y.1 := congrArg Prod.fst he
    have h : x.1.val + lift (v x.1) x.2 = y.1.val + lift (v y.1) y.2 :=
      congrArg Prod.snd he
    rw [e,w] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) e
  have le := Fintype.card_le_of_injective code inj
  have cv : Fintype.card Vec ≤ Fintype.card (S.val → F) :=
    Fintype.card_subtype_le _
  rw [Fintype.card_fun,rows_card] at cv
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun (α := ↥T.val),rows_card] at le
  rw [count_eq,Nat.card_eq_fintype_card]
  exact le.trans (Nat.mul_le_mul_right _ cv)

theorem puncture_count (m n r t : ℕ) :
    count (bad (F:=F) (m:=m) (n:=n) r t) * Fintype.card F^t ≤
      m.choose r * n.choose t * Fintype.card F^r * Fintype.card (Fin m → Fin n → F) := by
  let E := fun (A : Fin m → Fin n → F) (w : Rows m r × Rows n t) =>
    dependent A w.1 w.2
  have bound : count (bad (F:=F) (m:=m) (n:=n) r t) ≤ ∑ A, count (E A) := by
    rw [count_sum]
    apply Finset.sum_le_sum
    intro A _
    split_ifs with h
    · obtain ⟨S,T,d⟩ := h
      exact Four.positive_count (p := E A) (S,T) d
    · exact Nat.zero_le _
  rw [count_swap] at bound
  apply (Nat.mul_le_mul_right _ bound).trans
  rw [Finset.sum_mul]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    fixed_bad (F:=F) w.1 w.2)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_prod,Rows,
    Fintype.card_coe, Finset.card_powersetCard, Fintype.card_fin,mul_assoc]
  exact le_rfl
end
end TernaryLWE.Extension
