module

public import SemaevSchemeMatrix
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorInvertibleSheaf
public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafPullbackComap

/-! The signed fibre is the Cartier pullback of the origin. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksPicardDiagonal

open AlgebraicGeometry CategoryTheory SemaevGeometry.SchemeFibre
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

variable {K : Type u} [Field K]
variable (E : Over (Spec (CommRingCat.of K))) [GrpObj E] [IsCommMonObj E]

/-- The ideal of the signed fibre as a closed subscheme of the ambient power. -/
abbrev signedFibreIdeal {n : ℕ} (signs : Fin n → Bool) (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) :
    (power E n).left.IdealSheafData := (signedSumFibreι E signs target).left.ker

/-- Flat pullback of the origin divisor makes each signed fibre effective Cartier. -/
theorem signedFibreIdeal_isEffectiveCartier [Flat E.hom]
    [IsClosedImmersion (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left]
    (origin : Stacks.Divisors.IsEffectiveCartierDivisor (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
    {n : ℕ} (signs : Fin (n+1) → Bool) (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) :
    Stacks.Divisors.IsEffectiveCartierDivisor (signedFibreIdeal E signs target) := by
  let f := (signedSumDifference E signs target).left
  let : Flat f := signedSumDifference_flat E signs target
  have h : Stacks.Divisors.IsEffectiveCartierDivisor ((1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker.comap f) :=
    Stacks.Divisors.isPullbackDefined_of_flat f _ origin
  exact Eq.mp (congrArg Stacks.Divisors.IsEffectiveCartierDivisor
    (signedSumFibre_ker_eq_origin_comap E signs target)) h

/-- The ideal sheaf of a signed fibre is the pullback of the ideal sheaf of the origin. -/
def signedFibreIdeal_pullbackIso [Flat E.hom] [IsClosedImmersion (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left]
    (origin : Stacks.Divisors.IsEffectiveCartierDivisor (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
    {n : ℕ} (signs : Fin (n+1) → Bool) (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) :
    (Scheme.Modules.pullback (signedSumDifference E signs target).left).obj
      (Stacks.Divisors.negativeTwist' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker) ≅
        Stacks.Divisors.negativeTwist' (signedFibreIdeal E signs target) := by
  let f := (signedSumDifference E signs target).left
  let : Flat f := signedSumDifference_flat E signs target
  let := origin
  let e := Stacks.Divisors.pullbackIdealSheafComapIso f (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker
    (Stacks.Divisors.isPullbackDefined_of_flat f _ origin)
  exact e ≪≫ eqToIso (congrArg (fun I => Stacks.Divisors.negativeTwist' I)
    (signedSumFibre_ker_eq_origin_comap E signs target))

end SemaevGeometry.StacksPicardDiagonal

#print axioms SemaevGeometry.StacksPicardDiagonal.signedFibreIdeal_isEffectiveCartier
#print axioms SemaevGeometry.StacksPicardDiagonal.signedFibreIdeal_pullbackIso
