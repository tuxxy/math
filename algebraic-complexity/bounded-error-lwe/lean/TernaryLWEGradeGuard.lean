import TernaryLWECubicFamily

/-! A nonzero polynomial in the actual row entries testing exactness
of one grade of the fixed-grid leading complex. -/
namespace TernaryLWE.Ext
open MvPolynomial
open scoped Classical
noncomputable section

variable (F : Type) {K σ ι : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype σ] [Fintype ι] [DecidableEq ι]
  {t k : ℕ}

omit [Fintype K] [Fintype σ] [Algebra F K] [Field F] in
theorem cut_exists (S : Submodule K (Grid F σ K)) :
    ∃ r : Grid F σ K →ₗ[K] Grid F σ K, ∀ x, r x = 0 ↔ x ∈ S := by
  obtain ⟨g,hg⟩ := split_map S.subtype
  refine ⟨LinearMap.id - S.subtype.comp g,fun x => ?_⟩
  change x - S.subtype (g x) = 0 ↔ _
  rw [sub_eq_zero]
  exact ⟨fun h => h.symm ▸ (g x).property,fun h => (hg ⟨x,h⟩).symm⟩

def cut (S : Submodule K (Grid F σ K)) := (cut_exists F S).choose

def firstMap (k : ℕ) (x : ι × σ → K) : multSpace F K σ ι k →ₗ[K] Grid F σ K :=
  (cut F (level F (k+3))).comp ((action F (array x)).comp (multSpace F K σ ι k).subtype)

def secondMap (t k : ℕ) (x : ι × σ → K) : motions F K σ ι t k →ₗ[K] multSpace F K σ ι k where
  toFun z := ⟨z.val x,bd_bounded F (array x) (z.property.2 x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq ι] [Fintype K] in
theorem first_ker (x : ι × σ → K) (a : multSpace F K σ ι k) :
    firstMap F k x a = 0 ↔ action F (array x) a.val ∈ level F (k+3) :=
  (cut_exists F _).choose_spec _

omit [Fintype ι] [Fintype K] in
theorem second_range (x : ι × σ → K) (a : motions F K σ ι t k) :
    (secondMap F t k x a).val ∈ cols F (array x) t k := a.property.2 x

omit [DecidableEq ι] [Fintype K] in
variable [Fintype F] in
theorem first_poly (t : ℕ) (a : multSpace F K σ ι k) :
    (fun x => firstMap F k x a) ∈ families K (ι × σ) (Grid F σ K) (2*t+3) := by
  have H : (fun x => action F (array x) a.val) ∈ families K (ι × σ) (Grid F σ K) (2*t+3) := by
    have eq : (fun x => action F (array x) a.val) =
        ∑ i, (fun x => a.val i * top F (array x i)) := by
      funext x
      simp only [action_apply,Finset.sum_apply]
    rw [eq]
    exact Submodule.sum_mem _ (fun i _ => family_map (lead_family F i t)
      (LinearMap.mulLeft K (a.val i)))
  exact family_map H (cut F (level F (k+3)))

omit [Fintype K] [Fintype ι] in
theorem second_poly (z : motions F K σ ι t k) :
    (fun x => secondMap F t k x z) ∈ families K (ι × σ) (multSpace F K σ ι k) (2*t+3) :=
  family_subtype _ z.property.1

omit [Fintype K] in
variable [Fintype F] in
theorem maps_exact (x : ι × σ → K) :
    Exact F (array x) t k ↔
      ∀ a, firstMap F k x a = 0 → ∃ z, secondMap F t k x z = a := by
  constructor
  · intro ea a ha
    obtain ⟨z,hz⟩ := bd_motion F x (ea a.val (fun i => a.property i (Set.mem_univ _))
      ((first_ker F x a).mp ha))
    exact ⟨z,Subtype.ext hz⟩
  · intro h a da ha
    let u : multSpace F K σ ι k := ⟨a,fun i _ => da i⟩
    obtain ⟨z,hz⟩ := h u ((first_ker F x u).mpr ha)
    have hh := second_range F x z
    rwa [hz] at hh

variable [Fintype F] [ExpChar K (Fintype.card F)] in
theorem grade_guard (A : ι → σ → K) (hq : Fintype.card F = 2*t+3) (good : Exact F A t k) :
    ∃ P : MvPolynomial (ι × σ) K, eval (Function.uncurry A) P = 1 ∧
      P.totalDegree ≤ Module.finrank K (multSpace F K σ ι k) * Fintype.card F ∧
      ∀ x, eval x P ≠ 0 → Exact F (array x) t k := by
  obtain ⟨P,ep,dp,trans⟩ := family_det (2*t+3) (firstMap F (ι := ι) (σ := σ) (K := K) k)
    (secondMap F t k) (first_poly F t) (second_poly F)
    (fun x z => (first_ker F x _).mpr (bd_cycle F (array x) hq (second_range F x z)))
    (Function.uncurry A) ((maps_exact F (k := k) (t := t) (Function.uncurry A)).mp good)
  rw [← hq] at dp
  exact ⟨P, ep, dp,fun x hx => (maps_exact F x).mpr (trans x hx)⟩

end
end TernaryLWE.Ext

