module

public import SemaevStacksProjectivePoint
public import Mathlib.Algebra.Polynomial.Homogenize
public import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFieldPoint
public import StacksFrontier.Algebra.Category.ModuleCat.ExtendScalarsBaseRing
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.Basic
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.TildeTensorComparison

/-! Scalar evaluation of the actual twisting section at a rational point. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksP1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open MvPolynomial Stacks.SymmetricAway
open scoped ChangeOfRings TensorProduct

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The chosen chart trivialization also trivializes the sections after inverse image. -/
def affinePullbackTrivialization {X Y : Scheme.{u}} (f : Y ⟶ X)
    (L : X.Modules) [L.IsQuasicoherent] {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ f ⁻¹ᵁ U)
    (e : Γ(L,U) ≃ₗ[Γ(X,U)] Γ(X,U)) :
    Γ((Scheme.Modules.pullback f).obj L,V) ≃ₗ[Γ(Y,V)] Γ(Y,V) :=
  ((affinePullbackSectionsBaseChangeIso f L hU hV h).symm ≪≫
    (ModuleCat.extendScalars (f.appLE U V h).hom).mapIso e.toModuleIso ≪≫
    ModuleCat.ExtendScalars.objSelfIso (f.appLE U V h).hom).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 1024 in
theorem affinePullbackTrivialization_pullbackSection {X Y : Scheme.{u}} (f : Y ⟶ X)
    (L : X.Modules) [L.IsQuasicoherent] {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ f ⁻¹ᵁ U)
    (e : Γ(L,U) ≃ₗ[Γ(X,U)] Γ(X,U)) (b : Γ(L,U)) :
    affinePullbackTrivialization f L hU hV h e (Scheme.Modules.pullbackSection f L U V h b) =
      (f.appLE U V h).hom (e b) := by
  let φ := (f.appLE U V h).hom
  let a := affinePullbackSectionsBaseChangeIso f L hU hV h
  have hb : a.inv (Scheme.Modules.pullbackSection f L U V h b) = (1 : Γ(Y,V)) ⊗ₜ[Γ(X,U),φ] b := by
    rw [← affinePullbackSectionsBaseChangeIso_one_tmul f L hU hV h]
    exact Iso.hom_inv_id_apply a _
  change (ModuleCat.ExtendScalars.objSelfIso φ).hom
    ((ModuleCat.extendScalars φ).map e.toModuleIso.hom
      (a.inv (Scheme.Modules.pullbackSection f L U V h b))) = _
  rw [hb, ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.objSelfIso_hom_tmul, one_mul]
  rfl

variable {K : Type u} [Field K]

local notation "Line" => AlgebraicGeometry.Proj (pointLineGrading K)

/-- The twist in the degree `d • 1` used by the degree-one affine chart. -/
abbrev pointTwist (d : ℕ) : (Line).Modules :=
  twistingSheafModule (pointLineGrading K) ((d • (1 : ℕ) : ℕ) : ℤ)

theorem pointTwist_eq_twistingSheaf (d : ℕ) :
    pointTwist (K := K) d = twistingSheaf (pointLineGrading K) (d : ℤ) := by
  change twistingSheaf (pointLineGrading K) ((d • (1 : ℕ) : ℕ) : ℤ) = _
  rw [show d • (1 : ℕ) = d by simp]

theorem pointTwist_isQuasicoherent (d : ℕ) : (pointTwist (K := K) d).IsQuasicoherent := by
  let _ : AlgebraicGeometry.SheafOfModules.IsInvertible (Line).sheaf.obj
      (Line).ringCatSheaf.property (pointTwist d) :=
    algebraicGeometry_isInvertible_twistingSheaf (pointLineGrading K)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 2) K) _
  exact AlgebraicGeometry.isQuasicoherent_of_isInvertible _

attribute [local instance] pointTwist_isQuasicoherent

/-- Read the inverse image of `O(d)` in the frame `X_i^d`. -/
def pointSectionCoordinate (i : Fin 2) (x : Fin 2 → K) (d : ℕ) :
    Γ((Scheme.Modules.pullback (pointChartMorphism i x)).obj (pointTwist d),⊤)
      ≃ₗ[Γ(Spec (.of K),⊤)] Γ(Spec (.of K),⊤) :=
  affinePullbackTrivialization (pointChartMorphism i x) (pointTwist d)
    (Proj.isAffineOpen_basicOpen _ _ (X_mem_homogeneousSubmodule_one i) Nat.one_pos)
    (isAffineOpen_top _) (pointChartMorphism_preimage_basicOpen i x).ge
    (twistTrivialization _ (X_mem_homogeneousSubmodule_one i) d)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- Pulling back the degree-`d` section evaluates its homogeneous numerator in the chosen
normalized coordinates. -/
theorem pointSectionCoordinate_degreeSection (i : Fin 2) (x : Fin 2 → K) (one : x i = 1)
    (d : ℕ) (f : pointLineGrading K (d • (1 : ℕ))) :
    pointSectionCoordinate i x d
      (pullbackGlobalSections (pointChartMorphism i x) (pointTwist d) (degreeSection _ (d • (1 : ℕ)) f)) =
        (Scheme.ΓSpecIso (.of K)).inv.hom (eval x f.val) := by
  let U := Proj.basicOpen (pointLineGrading K) (X i)
  let h := (pointChartMorphism_preimage_basicOpen i x).ge
  let g := pointChartMorphism i x
  let L := pointTwist (K := K) d
  have htop : (⊤ : (Spec (.of K)).Opens) ≤ g ⁻¹ᵁ (⊤ : (Line).Opens) := by simp
  rw [pullbackGlobalSections_eq_pullbackSection g L htop,
    ← pullbackSection_res_source g L (le_top : U ≤ ⊤) htop h,
    pointSectionCoordinate, affinePullbackTrivialization_pullbackSection,
    twistTrivialization_restrict_degreeSection, chartFraction]
  exact pointChartMorphism_appLE_mkChart i x one d f.val (by simpa [nsmul_eq_mul] using f.property)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A coordinate over the ring of global functions of `Spec K` gives a coordinate over `K`. -/
def rationalFibreScalar (F : (Spec (.of K)).Modules)
    (e : Γ(F,⊤) ≃ₗ[Γ(Spec (.of K),⊤)] Γ(Spec (.of K),⊤)) :
    (moduleSpecΓFunctor (R := CommRingCat.of K)).obj F ≃ₗ[K] K := by
  let ε := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  refine { (e.toAddEquiv.trans ε.toAddEquiv) with map_smul' := ?_ }
  intro r s
  change ε (e (ε.symm r • (show Γ(F,⊤) from s))) = r * ε (e s)
  rw [map_smul, smul_eq_mul, map_mul, ε.apply_symm_apply]

/-- The scalar of a projective-line section at a rational point, in the normalized frame. -/
abbrev pointSectionScalar (i : Fin 2) (x : Fin 2 → K) (d : ℕ) :
    (moduleSpecΓFunctor (R := CommRingCat.of K)).obj
      ((Scheme.Modules.pullback (pointChartMorphism i x)).obj (pointTwist d)) ≃ₗ[K] K :=
  rationalFibreScalar _ (pointSectionCoordinate i x d)

theorem pointSectionScalar_degreeSection (i : Fin 2) (x : Fin 2 → K) (one : x i = 1)
    (d : ℕ) (f : pointLineGrading K (d • (1 : ℕ))) :
    pointSectionScalar i x d
      (pullbackGlobalSections (pointChartMorphism i x) (pointTwist d) (degreeSection _ (d • (1 : ℕ)) f)) =
        eval x f.val := by
  change (Scheme.ΓSpecIso (.of K)).hom (pointSectionCoordinate i x d _) = _
  rw [pointSectionCoordinate_degreeSection i x one, Iso.inv_hom_id_apply]

/-- The degree-`d` homogenization of an affine polynomial as a section of `O(d)`. -/
def homogenizedPointSection (d : ℕ) (p : Polynomial K) : Γ(pointTwist (K := K) d, ⊤) :=
  degreeSection (pointLineGrading K) (d • (1 : ℕ)) ⟨p.homogenize d, by
    change p.homogenize d ∈ homogeneousSubmodule (Fin 2) K (d • (1 : ℕ))
    rw [show d • (1 : ℕ) = d by simp]
    exact (MvPolynomial.mem_homogeneousSubmodule d _).mpr (Polynomial.isHomogeneous_homogenize p)⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem pointSectionScalar_homogenized (i : Fin 2) (x : Fin 2 → K) (one : x i = 1)
    (d : ℕ) (p : Polynomial K) :
    pointSectionScalar i x d
      (pullbackGlobalSections (pointChartMorphism i x) (pointTwist d) (homogenizedPointSection d p)) =
        eval x (p.homogenize d) := by
  unfold homogenizedPointSection
  exact pointSectionScalar_degreeSection i x one d _

end SemaevGeometry.StacksP1

#print axioms SemaevGeometry.StacksP1.pointSectionCoordinate_degreeSection
#print axioms SemaevGeometry.StacksP1.pointSectionScalar_degreeSection
#print axioms SemaevGeometry.StacksP1.pointSectionScalar_homogenized
