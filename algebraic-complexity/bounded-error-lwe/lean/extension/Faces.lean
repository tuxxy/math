import Pruning

/-! Evaluate on all coordinate faces at once. The alternating sum
detects exactly one variable support, independently of the exponents. -/
namespace TernaryLWE.Extension
open MvPolynomial
open scoped Classical
noncomputable section

variable {F σ : Type} [Field F] [DecidableEq σ]

abbrev FaceFn (σ F : Type) := Finset σ → F

def onFaces (x : σ → F) : MvPolynomial σ F →ₗ[F] FaceFn σ F where
  toFun p U := eval (base U x) p
  map_add' p q := by ext U; simp
  map_smul' a p := by ext U; simp

def gate (T : Finset σ) : FaceFn σ F →ₗ[F] FaceFn σ F where
  toFun f U := if T ⊆ U then f U else 0
  map_add' f g := by ext U; simp; split <;> simp
  map_smul' a f := by ext U; simp

def alt (U : Finset σ) : FaceFn σ F →ₗ[F] F where
  toFun f := ∑ V ∈ U.powerset, (-1:F)^V.card * f V
  map_add' f g := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.mul_sum,mul_left_comm]

lemma alt_insert {i : σ} {U : Finset σ} (hi : i ∉ U) (f : FaceFn σ F) :
    alt (insert i U) f = alt U (fun V => f V - f (insert i V)) := by
  change (∑ V ∈ (insert i U).powerset, (-1:F)^V.card * f V) = _
  rw [Finset.sum_powerset_insert hi,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro V hv
  rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_powerset.mp hv h)),pow_succ]
  ring

lemma alt_off {T U : Finset σ} (ne : T ≠ U) (a : F) :
    alt U (fun V => if T ⊆ V then a else 0) = 0 := by
  by_cases inc : T ⊆ U
  · obtain ⟨i,hi,miss⟩ := (Finset.ssubset_iff_of_subset inc).mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨inc,ne⟩)
    have h (V : Finset σ) : T ⊆ insert i V ↔ T ⊆ V := by
      exact ⟨fun h j hj => (Finset.mem_insert.mp (h hj)).resolve_left
        (fun e => miss (e ▸ hj)), fun h => h.trans (Finset.subset_insert _ _)⟩
    rw [← Finset.insert_erase hi,alt_insert (Finset.notMem_erase i U)]
    simp [h]
    exact map_zero _
  apply Finset.sum_eq_zero
  intro V hv
  simp [show ¬T ⊆ V from fun s => inc (s.trans (Finset.mem_powerset.mp hv))]

lemma face_mono (x : σ → F) (T : Finset σ) (a : F) (d : σ →₀ ℕ) :
    gate T (onFaces x (monomial d a)) =
      fun V => if T ∪ d.support ⊆ V then eval x (monomial d a) else 0 := by
  ext V
  change (if T ⊆ V then eval (base V x) (monomial d a) else 0) = _
  simp only [Finset.union_subset_iff]
  by_cases ht : T ⊆ V
  · simp only [ht,ite_true,true_and]
    by_cases sub : d.support ⊆ V
    · rw [ite_eq_left sub,eval_monomial,eval_monomial]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp [base,sub hi]
    obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp sub
    rw [ite_eq_right sub,eval_monomial,Finsupp.prod,Finset.prod_eq_zero hi,mul_zero]
    simp [base,miss,zero_pow (Finsupp.mem_support_iff.mp hi)]
  simp [ht]

theorem alt_vanish (x : σ → F) (T U : Finset σ) (p : MvPolynomial σ F)
    (miss : ∀ d ∈ p.support, T ∪ d.support ≠ U) :
    alt U (gate T (onFaces x p)) = 0 := by
  rw [← support_sum_monomial_coeff p,map_sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  rw [face_mono]
  exact alt_off (miss d hd) _

lemma alt_below (x : σ → F) (U : Finset σ) (p : MvPolynomial σ F)
    (miss : ∀ d ∈ p.support, d.support ≠ U) : alt U (onFaces x p) = 0 := by
  have eq : gate ∅ (onFaces x p) = onFaces x p := by ext V; simp [gate]
  rw [← eq]
  exact alt_vanish x ∅ U p (by simpa only [Finset.empty_union] using miss)

lemma face_zero {p : MvPolynomial σ F} (deg : p.totalDegree ≤ 2) {x : σ → F}
    (van : ∀ U : Finset σ, U.card ≤ 2 → onFaces x p U = 0) (U : Finset σ) :
    onFaces x p U = 0 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.card ≤ 2
    · exact van U h
    have z := alt_below x U p (by
      intro d hd eq
      exact h (eq ▸ (support_card p hd).trans deg))
    change (∑ V ∈ U.powerset, (-1:F)^V.card * onFaces x p V) = 0 at z
    rw [Finset.sum_eq_single_of_mem U (Finset.mem_powerset.mpr (Finset.Subset.refl _))] at z
    · exact (mul_eq_zero.mp z).resolve_left (by simp)
    intro V hv ne
    rw [ih V (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hv,ne⟩),mul_zero]

variable [Fintype σ] [DecidableEq F]

theorem detect_low (three : (ternary F).card = 3) {p : MvPolynomial σ F}
    (ne : p ≠ 0) (deg : p.totalDegree ≤ 2) :
    ∃ x : σ → F, (∀ i, x i ≠ 0) ∧ ∃ U : Finset σ, U.card ≤ 2 ∧ onFaces x p U ≠ 0 := by
  by_contra! h
  apply ne
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => ternary F)
  · intro j
    exact (degreeOf_le_totalDegree _ _).trans_lt (by omega)
  intro x _
  let y := fun j => if x j = 0 then 1 else x j
  let V := Finset.univ.filter (fun j => x j ≠ 0)
  have he : base V y = x := by
    ext j
    by_cases hj : x j = 0 <;> simp [base,y,V,hj]
  have z := face_zero deg (h y (fun i => by unfold y; split <;> simp_all)) V
  change eval (base V y) p = 0 at z
  rwa [he] at z

end
end TernaryLWE.Extension
