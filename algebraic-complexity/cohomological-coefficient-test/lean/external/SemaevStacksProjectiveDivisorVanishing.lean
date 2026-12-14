module

public import SemaevStacksSignedCartierLayer
public import SemaevStacksProductCover
public import SemaevStacksDivisorTrace
public import SemaevStacksDivisorInjectivity
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular

/-! Descent of signed-fibre vanishing to the projective Cartier divisor. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksFibreVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open SemaevGeometry.SchemeFibre SemaevGeometry.StacksPicardDiagonal SemaevGeometry.StacksProduct
open SemaevGeometry.ProductRank Stacks.Morphisms
open SemaevGeometry.StacksDivisorInjectivity
open Stacks.Divisors (IsEffectiveCartierDivisor)
open Stacks.SheafOfModules (IsInvertible picardClass pullbackPicardClass sheafTensorMonoidal)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open scoped CategoryTheory.MonObj

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

local instance schemeModulesMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {K : Type u} [Field K]

set_option backward.isDefEq.respectTransparency false in
/-- With the signed-fibre support cover, the projective divisor has vanishing below `k` for
the product of `O(-A)` on the angular axes and `O(B)` on the exterior axes. -/
theorem isZero_Hgroup_projectiveDivisor_below {p k m : ℕ} [Fact p.Prime] [CharP K p]
    (E : Over (Spec (CommRingCat.of K))) [GrpObj E] [IsCommMonObj E]
    [IsAbelianVariety K E] [IsCurve K E.hom] [Flat E.hom] [UniversallyOpen E.hom]
    (cube : Stacks.Groupoids.HasTheoremOfTheCube E)
    [IsClosedImmersion (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left] (two : (2 : ZMod p) ≠ 0)
    (rank : ∀ d : ℤ, (d : K) ≠ 0 → ∃ e : ℕ,
      IsFiniteLocallyFreeOfRank ((𝟙 E : E ⟶ E) ^ d).left e ∧ (e : K) ≠ 0)
    (origin : IsEffectiveCartierDivisor (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
    (dim : topologicalKrullDim E.left ≤ 1)
    (degreeOne : let _ := origin
      @invertibleCurveDegree K _ E.left E.hom _ dim
        (Stacks.Divisors.invertibleSheaf' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
        (Stacks.Divisors.invertibleSheaf_isInvertible (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker) = 1)
    (f : E ⟶ coefficientProjectiveLine K) (hf : IsFiniteLocallyFreeOfRank f.left 2)
    (hOne : let _ := origin
      pullbackPicardClass f.left (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)
        (StacksProjectiveTwist.isInvertible_twistingSheaf K 1 1) =
          (2 : ℤ) • Stacks.Divisors.picardClass (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
    (A B : ℤ) (hB : 0 ≤ B) (inequality : (k : ℤ)*B < ((m : ℤ)+1)*A)
    (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) (I : (power (coefficientProjectiveLine K) (k+m+1)).left.IdealSheafData)
    (cartierI : IsEffectiveCartierDivisor I)
    (cover : ∀ x ∈ (I.comap (CategoryTheory.Limits.Pi.map (fun _ : Fin (k+m+1) => f)).left).supportSet,
      ∃ s : Fin (k+m+1) → Bool, x ∈ (signedFibreIdeal E s target).supportSet)
    {q : ℕ} (below : q < k) :
    let P := coefficientProjectiveLine K
    let e := (powerIsoFold P (k+m+1)).hom.left
    let L := (Scheme.Modules.pullback e).obj (foldBox P (signedProjectiveTwist K k m A B))
    IsZero (Hgroup I.subscheme.ringCatSheaf ⊤ q ((Scheme.Modules.pullback I.subschemeι).obj L)) := by
  let _ := origin
  let P := coefficientProjectiveLine K
  let n := k+m+1
  let h := (CategoryTheory.Limits.Pi.map (fun _ : Fin n => f)).left
  let e := (powerIsoFold P n).hom.left
  let F := signedProjectiveTwist K k m A B
  let W := foldBox P F
  let V := (Scheme.Modules.pullback e).obj W
  let M := (Scheme.Modules.pullback h).obj V
  let invW := isInvertible_foldBox P n F (signedProjectiveTwist_isInvertible (K := K) k m A B)
  let invV := isInvertible_pullback e W invW
  let invM := isInvertible_pullback h V invV
  have ambientClass : picardClass (power E n).left.presheaf (power E n).left.ringCatIsSheaf M invM =
      signedCoordinateClass (k := k) (m := m) E A B
        (Stacks.Divisors.invertibleSheaf' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
        (Stacks.Divisors.isInvertible_invertibleSheaf_picard (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker) := by
    calc
      _ = Stacks.Picard.schemePullbackClassHom h
          (picardClass (power P n).left.presheaf (power P n).left.ringCatIsSheaf V invV) :=
        picardClass_pullback h V invV
      _ = Stacks.Picard.schemePullbackClassHom h (pullbackPicardClass e W invW) :=
        congrArg (Stacks.Picard.schemePullbackClassHom h)
          ((picardClass_pullback e W invW).trans (schemePullbackClass_of_bundle e W invW))
      _ = pullbackPicardClass (h ≫ e) W invW := schemePullbackClassHom_pullbackPicardClass h e W invW
      _ = _ := signedCoordinateClass_of_projectiveTwists E f A B _ _ hOne
  let D := I.comap h
  have rankH : IsFiniteLocallyFreeOfRank h (2^n) := rank_power_map f 2 n hf
  let _ := rankH
  let _ : IsFiniteLocallyFree h := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree h (2^n)
  let _ : Flat h := IsFiniteLocallyFree.flat h
  have vanishingD := isZero_Hgroup_of_signedFibre_support_cover E cube two rank origin dim degreeOne
    A B hB inequality M invM ambientClass target D (Stacks.Divisors.isPullbackDefined_of_flat h I cartierI)
    cover below
  have twoK : (2 : K) ≠ 0 := fun eq =>
    two ((ZMod.natCast_eq_zero_iff 2 p).2 ((CharP.cast_eq_zero_iff K p 2).1 eq))
  have nonzero : ((2^n : ℕ) : K) ≠ 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using pow_ne_zero n twoK
  exact SemaevGeometry.StacksCohomology.isZero_Hgroup_of_finiteLocallyFree_idealComap
    h (power P n).hom (2^n) rankH nonzero I V invV q vanishingD

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The signed-fibre vanishing makes multiplication by the regular section injective on the
cohomology group used in the coefficient test. -/
theorem injective_Hgroup_map_projective_section_mul {p k m : ℕ} [Fact p.Prime] [CharP K p]
    (E : Over (Spec (CommRingCat.of K))) [GrpObj E] [IsCommMonObj E]
    [IsAbelianVariety K E] [IsCurve K E.hom] [Flat E.hom] [UniversallyOpen E.hom]
    (cube : Stacks.Groupoids.HasTheoremOfTheCube E)
    [IsClosedImmersion (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left] (two : (2 : ZMod p) ≠ 0)
    (rank : ∀ d : ℤ, (d : K) ≠ 0 → ∃ e : ℕ,
      IsFiniteLocallyFreeOfRank ((𝟙 E : E ⟶ E) ^ d).left e ∧ (e : K) ≠ 0)
    (origin : IsEffectiveCartierDivisor (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
    (dim : topologicalKrullDim E.left ≤ 1)
    (degreeOne : let _ := origin
      @invertibleCurveDegree K _ E.left E.hom _ dim
        (Stacks.Divisors.invertibleSheaf' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
        (Stacks.Divisors.invertibleSheaf_isInvertible (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker) = 1)
    (f : E ⟶ coefficientProjectiveLine K) (hf : IsFiniteLocallyFreeOfRank f.left 2)
    (hOne : let _ := origin
      pullbackPicardClass f.left (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)
        (StacksProjectiveTwist.isInvertible_twistingSheaf K 1 1) =
          (2 : ℤ) • Stacks.Divisors.picardClass (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
    (A B : ℤ) (hB : 0 ≤ B) (inequality : (k : ℤ)*B < ((m : ℤ)+1)*A)
    (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E)
    (L M : (power (coefficientProjectiveLine K) (k+m+1)).left.Modules)
    [hL : IsInvertible _ _ L] [hM : IsInvertible _ _ M]
    (s : L.sections) (hs : IsRegularSection _ _ s)
    (coefficient : let P := coefficientProjectiveLine K
      let e := (powerIsoFold P (k+m+1)).hom.left
      M ⊗ L ≅ (Scheme.Modules.pullback e).obj (foldBox P (signedProjectiveTwist K k m A B)))
    (cover : let X := (power (coefficientProjectiveLine K) (k+m+1)).left
      let _ : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
        Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL
      let I := zeroScheme X L (s.eval (op ⊤))
      ∀ x ∈ (I.comap (CategoryTheory.Limits.Pi.map (fun _ : Fin (k+m+1) => f)).left).supportSet,
        ∃ signs : Fin (k+m+1) → Bool, x ∈ (signedFibreIdeal E signs target).supportSet)
    {q : ℕ} (below : q < k) :
    let X := (power (coefficientProjectiveLine K) (k+m+1)).left
    Function.Injective ((Hfunctor X.ringCatSheaf ⊤ (q+1)).map
      ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s)) := by
  let X := (power (coefficientProjectiveLine K) (k+m+1)).left
  let invL : IsInvertible X.presheaf X.ringCatSheaf.property L := hL
  let invM : IsInvertible X.presheaf X.ringCatSheaf.property M := hM
  let _ : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ invL
  let I := zeroScheme X L (s.eval (op ⊤))
  have hI : IsEffectiveCartierDivisor I :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).mpr hs
  have vanishes := isZero_Hgroup_projectiveDivisor_below E cube two rank origin dim degreeOne f hf hOne
    A B hB inequality target I hI cover below
  exact @injective_Hgroup_map_section_mul X L M invL invM s hs q
    (vanishes.of_iso ((Hfunctor I.subscheme.ringCatSheaf ⊤ q).mapIso
      ((Scheme.Modules.pullback I.subschemeι).mapIso coefficient)))

end SemaevGeometry.StacksFibreVanishing

#print axioms SemaevGeometry.StacksFibreVanishing.isZero_Hgroup_projectiveDivisor_below
#print axioms SemaevGeometry.StacksFibreVanishing.injective_Hgroup_map_projective_section_mul
