import TernaryLWEDegree
import LWEImports

/-! A single determinant for exactness of a polynomial family of
two-step complexes. At a good specialization choose linear homotopies
s,t with s f + g t = 1. Its determinant works at every specialization,
including points where the two ranks might a priori differ. -/

namespace TernaryLWE
open MvPolynomial SemaevLastFall
noncomputable section

variable {K V W U : Type} [Field K]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module K V] [Module K W] [Module K U]

theorem split_map (f : V →ₗ[K] W) :
    ∃ r : W →ₗ[K] V, ∀ x, f (r (f x)) = f x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨r,hr⟩ := s.exists_extend
  refine ⟨r,fun x => ?_⟩
  have h : r (f x) = s (f.rangeRestrict x) :=
    DFunLike.congr_fun hr (f.rangeRestrict x)
  rw [h]
  exact congrArg Subtype.val
    (show f.rangeRestrict (s (f.rangeRestrict x)) = f.rangeRestrict x from
      DFunLike.congr_fun hs (f.rangeRestrict x))

theorem contract_at (f : V →ₗ[K] W) (g : U →ₗ[K] V)
    (hex : ∀ a, f a = 0 → ∃ b, g b = a) :
    ∃ (s : W →ₗ[K] V) (t : V →ₗ[K] U), s.comp f + g.comp t = LinearMap.id := by
  obtain ⟨s,hs⟩ := split_map f
  obtain ⟨r,hr⟩ := split_map g
  refine ⟨s,r.comp (LinearMap.id - s.comp f),?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨b,hb⟩ := hex (x - s (f x)) (by rw [map_sub, hs, sub_self])
  change s (f x) + g (r (x - s (f x))) = x
  rw [← hb, hr, hb, add_sub_cancel]

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq L]

def Middle (f : Matrix J I K) (g : Matrix I L K) :=
  ∀ a, f.mulVec a = 0 → ∃ b, g.mulVec b = a

theorem contract_matrix (f : Matrix J I K) (g : Matrix I L K)
    (hex : Middle f g) :
    ∃ (s : Matrix I J K) (t : Matrix L I K), s*f + g*t = 1 := by
  obtain ⟨s,t,h⟩ := contract_at (Matrix.toLin' f) (Matrix.toLin' g) hex
  refine ⟨LinearMap.toMatrix' s, LinearMap.toMatrix' t, Matrix.toLin'.injective ?_⟩
  rw [map_add, Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix', Matrix.toLin'_one, h]

omit [DecidableEq J] [DecidableEq L] in
theorem exact_of_det [Finite K] (f : Matrix J I K) (g : Matrix I L K)
    (s : Matrix I J K) (t : Matrix L I K) (zero : f*g = 0)
    (h : (s*f + g*t).det ≠ 0) : Middle f g := by
  let ker := {a : I → K // f.mulVec a = 0}
  let step : ker → ker := fun a =>
    ⟨g.mulVec (t.mulVec a.val), by rw [Matrix.mulVec_mulVec, zero, Matrix.zero_mulVec]⟩
  have eq (a : ker) : (s*f + g*t).mulVec a.val = (step a).val := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, a.property, Matrix.mulVec_zero, zero_add,
      ← Matrix.mulVec_mulVec]
  have inj : Function.Injective step := by
    intro a b hab
    apply Subtype.ext
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr h))
    rw [eq, eq, hab]
  intro a ha
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj (⟨a,ha⟩ : ker)
  exact ⟨t.mulVec x.val,congrArg (fun z : ker => z.val) hx⟩

variable {n : ℕ}
local notation "Pol" => MvPolynomial (Fin n) K

theorem determinant_guard [Finite K] (f : Matrix J I Pol) (g : Matrix I L Pol)
    (B : ℕ) (df : ∀ i j, (f i j).totalDegree ≤ B) (dg : ∀ i j, (g i j).totalDegree ≤ B)
    (zero : ∀ x, f.map (eval x) * g.map (eval x) = 0)
    (x₀ : Fin n → K) (hex : Middle (f.map (eval x₀)) (g.map (eval x₀))) :
    ∃ P : Pol, P ≠ 0 ∧ P.totalDegree ≤ Fintype.card I * B ∧
      ∀ x, eval x P ≠ 0 → Middle (f.map (eval x)) (g.map (eval x)) := by
  obtain ⟨s,t,h⟩ := contract_matrix _ _ hex
  let M : Matrix I I Pol := s.map C * f + g * t.map C
  have mapM (x : Fin n → K) :
      (eval x).mapMatrix M = s * f.map (eval x) + g.map (eval x) * t := by
    have sc : (s.map (C : K →+* Pol)).map (eval x) = s := by ext; simp
    have tc : (t.map (C : K →+* Pol)).map (eval x) = t := by ext; simp
    unfold M
    rw [RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _), Matrix.map_mul,
      Matrix.map_mul, sc, tc]
  refine ⟨M.det, detNonzeroOfSpecialization (eval x₀) M (by rw [mapM, h, Matrix.det_one]; exact one_ne_zero),
    detDegreeBound M B ?_, ?_⟩
  · intro i j
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp only [Matrix.mul_apply, Matrix.map_apply]
      apply totalDegree_finsetSum_le
      intro k _
      exact (totalDegree_mul _ _).trans (by simpa using df k j)
    · simp only [Matrix.mul_apply, Matrix.map_apply]
      apply totalDegree_finsetSum_le
      intro k _
      exact (totalDegree_mul _ _).trans (by simpa using dg i k)
  · intro x hx
    rw [RingHom.map_det, mapM] at hx
    exact exact_of_det _ _ _ _ (zero x) hx

end
end TernaryLWE
