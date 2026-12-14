module

public import SemaevStacksP1Multiplication
public import SemaevStacksP1Twists
public import SemaevStacksP1HomogeneousSections
public import SemaevStacksSectionMultiplyLocal
public import StacksFrontier.AlgebraicGeometry.TwistRigidity.Pointwise

/-! Multiplication by a homogeneous section, read as the map of Serre coefficient sheaves. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial TopologicalSpace MonoidalCategory
open SemaevGeometry.StacksProduct
open Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover
open scoped TensorProduct
open Stacks.ProjectiveCohomology Stacks.ProjectiveSpace.Cohomology
open Stacks.AlgebraicGeometry.RelativeProjTwists
open Stacks.AlgebraicGeometry.TwistRigidity
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra strictModules

namespace SemaevGeometry.StacksP1

variable {R : Type u} [CommRing R]

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every open, the map inducing bounded Serre multiplication is the canonical product
with the degree-d homogenized section. -/
theorem twistMultiply_app_eq_sectionProduct (a : ℤ) (d : ℕ) (p : R[X])
    (V : (AlgebraicGeometry.Proj (polyGrading R 1)).Opens)
    (s : (twistingSheaf (polyGrading R 1) a).val.obj (op V)) :
    (twistMultiply a (a+d) d rfl p).val.app (op V) s =
      absoluteTwistProduct (polyGrading R 1) a d V s (homogenizedSectionOn d p V) := by
  apply Subtype.ext
  funext y
  let T := y.1.asHomogeneousIdeal.toIdeal.primeCompl
  let c := p.homogenize d
  change LocalizedModule.map T (LinearMap.mul _ _ c) (s.1 y) =
    (absoluteTwistProduct (polyGrading R 1) a d V s (homogenizedSectionOn d p V)).1 y
  have hc : (homogenizedSectionOn d p V).1 y = LocalizedModule.mk c (1 : T) :=
    degreeSectionOn_apply (polyGrading R 1) d (Polynomial.isHomogeneous_homogenize p) V y
  have hp := absoluteTwistProduct_apply (polyGrading R 1) a d V s (homogenizedSectionOn d p V) y
  calc
    _ = c • (s.1 y) := localizedModule_map_mul T c (s.1 y)
    _ = Localization.mk c (1 : T) * (s.1 y) := by
      rw [Localization.mk_one_eq_algebraMap, Algebra.smul_def]
    _ = s.1 y * LocalizedModule.mk c (1 : T) := mul_comm _ _
    _ = _ := (hp.trans (congrArg (fun x => s.1 y * x) hc)).symm

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient sheaf map is multiplication by the homogenized global section. -/
theorem twistMultiply_eq_sectionMultiply (a e : ℤ) (d : ℕ) (h : a + (d : ℤ) = e) (p : R[X]) :
    twistMultiply a e d h p =
      sectionMultiply (Z := AlgebraicGeometry.Proj (polyGrading R 1)) (twistingSheaf (polyGrading R 1) a)
        ((twistingSheaf (polyGrading R 1) (d : ℤ)).unitHomEquiv.symm (homogenizedSections d p)) ≫
        (coefficientTwistTensorIso a e d h).hom := by
  subst e
  apply _root_.SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun U => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let Z := AlgebraicGeometry.Proj (polyGrading R 1)
  let M : Z.Modules := twistingSheaf (polyGrading R 1) a
  let L : Z.Modules := twistingSheaf (polyGrading R 1) (d : ℤ)
  let s : 𝟙_ Z.Modules ⟶ L := L.unitHomEquiv.symm (homogenizedSections d p)
  let t := (coefficientTwistTensorIso (R := R) a (a+d) d rfl).hom
  let t₀ := Stacks.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap (polyGrading R 1) a d
  let sU := homogenizedSectionOn d p U.unop
  let tensor (r : Γ(L, U.unop)) :=
    (PresheafOfModules.tensorSheafUnit M L).app U (x ⊗ₜ r)
  have atOne : s.val.app U (1 : Z.ringCatSheaf.obj.obj U) = sU :=
    (congrArg (fun z : L.sections => z.eval U) (L.unitHomEquiv.apply_symm_apply _)).trans
      (homogenizedSections_eval d p U.unop)
  have action : (sectionMultiply M s).val.app U x = tensor sU :=
    (sectionMultiply_app_unit_tmul (Z := Z) M s U.unop x).trans (congrArg tensor atOne)
  have ht : t = t₀ := coefficientTwistTensorIso_refl_hom (R := R) a d
  have comparison : t.val.app U (tensor sU) = absoluteTwistProduct (polyGrading R 1) a d U.unop x sU :=
    (congrArg (fun h => h.val.app U (tensor sU)) ht).trans rfl
  exact (twistMultiply_app_eq_sectionProduct a d p U.unop x).trans
    ((congrArg (fun y => t.val.app U y) action).trans comparison).symm

end SemaevGeometry.StacksP1

#print axioms SemaevGeometry.StacksP1.twistMultiply_app_eq_sectionProduct
#print axioms SemaevGeometry.StacksP1.twistMultiply_eq_sectionMultiply
