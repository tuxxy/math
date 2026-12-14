import TernaryLWEFour
import LWEImports

/-! A dual test for spanning the leading cubics. Every obstruction gives
a nonzero homogeneous cubic in the row coordinates that vanishes on all
sampled rows. The probability estimate counts these tests just once. -/
namespace TernaryLWE.Four
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ]
local notation "P" => MvPolynomial σ F

def Spans (A : ι → σ → F) : Prop :=
  ∀ p : P, p.IsHomogeneous 3 → (∀ i, eval (A i) p = 0) → p = 0

def testPoly (ℓ : P →ₗ[F] F) : P :=
  ∑ i, ∑ j, ∑ k, C (ℓ (X i * (X j * X k))) * (X i * (X j * X k))

theorem test_homogeneous (ℓ : P →ₗ[F] F) : (testPoly ℓ).IsHomogeneous 3 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  apply IsHomogeneous.sum
  intro k _
  exact (isHomogeneous_C _ _).mul
    ((isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)))

theorem eval_test (ℓ : P →ₗ[F] F) (a : σ → F) :
    eval a (testPoly ℓ) = ℓ (form a ^ 3) := by
  rw [show form a ^ 3 = form a * (form a * form a) by ring]
  simp only [form, testPoly, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [show C (a k) * X k * (C (a j) * X j * (C (a i) * X i)) =
    C (a i * (a j * a k)) * (X i * (X j * X k)) by rw [map_mul,map_mul]; ring,
    ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

theorem form_plus (a b : σ → F) : form (a + b) = form a + form b := by
  simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem polarize (six : (6 : F) ≠ 0) (ℓ : P →ₗ[F] F)
    (zero : ∀ a, ℓ (form a ^ 3) = 0) (a b c : σ → F) :
    ℓ (form a * (form b * form c)) = 0 := by
  have eq : (6 : F) • (form a * (form b * form c)) =
      form (a+b+c)^3 - form (a+b)^3 - form (a+c)^3 - form (b+c)^3 +
        form a^3 + form b^3 + form c^3 := by
    simp only [smul_eq_C_mul, map_ofNat, form_plus]
    ring
  have h := congrArg ℓ eq
  simp only [map_smul, smul_eq_mul,map_add,map_sub,zero,sub_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left six

theorem affine_tail (a : σ → F) (z : F) :
    (form a^3 - sample a z).totalDegree ≤ 2 := by
  have h := form_degree a
  let t := form a
  let c : P := C z
  have ht : t.totalDegree ≤ 1 := h
  have hc : c.totalDegree = 0 := totalDegree_C z
  have diff : (t-c).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by omega)
  rw [show form a^3 - sample a z =
      c * (t*t + t*(t-c) + (t-c)*(t-c)) + (t-c) by unfold sample cube t c; ring]
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_mul _ _).trans ?_) (by omega)
  rw [hc, zero_add]
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_add _ _).trans (max_le
    ((totalDegree_mul _ _).trans (by omega)) ((totalDegree_mul _ _).trans (by omega))))
    ((totalDegree_mul _ _).trans (by omega))

theorem reduces_of_span [Fintype F] [DecidableEq F] (six : (6 : F) ≠ 0)
    {A : ι → σ → F} (full : Spans A) (b : ι → F) :
    Reduces (cappedSpace (system A b) 4) := by
  classical
  let V := cappedSpace (system A b) 4
  let W := V ⊔ restrictTotalDegree σ F 2
  have lo : restrictTotalDegree σ F 2 ≤ W := le_sup_right
  have hi (i j k : σ) : (X i * (X j * X k) : P) ∈ W := by
    by_contra miss
    obtain ⟨ℓ,ne,zero⟩ := separate miss
    have row (h : ι) : eval (A h) (testPoly ℓ) = 0 := by
      rw [eval_test]
      apply zero
      have seed : sample (A h) (b h) ∈ V := mem_cappedSpace_of_input
        (Or.inl ⟨h,rfl⟩) ((sample_degree _ _).trans (by decide))
      apply Submodule.mem_sup.mpr
      exact ⟨_,seed,_,(mem_restrictTotalDegree _ _ _).mpr (affine_tail _ _),
        add_sub_cancel ..⟩
    have allzero (a : σ → F) : ℓ (form a ^ 3) = 0 := by
      rw [← eval_test, full _ (test_homogeneous ℓ) row, map_zero]
    have h := polarize six ℓ allzero (unitRow i) (unitRow j) (unitRow k)
    rw [form_unit, form_unit, form_unit] at h
    exact ne h
  intro u hu
  obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp (cover_three W lo hi u hu)
  exact ⟨w,(mem_restrictTotalDegree _ _ _).mp hw,by rwa [← e,add_sub_cancel_right]⟩

end
end TernaryLWE.Four

