module

public import SemaevSchemeMatrix
public import SemaevStacksProductCover
public import SemaevStacksFactorTrace

/-!
# Reduction of matrix-map trace to integer multiplication

The rank of integer multiplication on the elliptic factor suffices to
split the matrix pullback after taking powers. The adjugate supplies the
second factor of multiplication by the determinant.
-/

public section

namespace SemaevGeometry.SchemeFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.RingedSpace Stacks.Morphisms
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing after an integer matrix pullback descends when multiplication
by its determinant on the underlying group is finite locally free of
invertible rank. The rank condition is only on the individual factor. -/
theorem isZero_Hgroup_of_matrix_pullback {K : Type u} [Field K]
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) [IsSeparated (power G n).hom]
    (e : ℕ) (rank : IsFiniteLocallyFreeOfRank ((𝟙 G : G ⟶ G) ^ A.det).left e)
    (he : (e : K) ≠ 0)
    (L : (power G n).left.Modules) [Stacks.Ample.IsInvertibleModule (power G n).left L] (q : ℕ)
    (upstairs : IsZero (Hgroup (power G n).left.ringCatSheaf ⊤ q
      ((Scheme.Modules.pullback (matrixMorphism G A).left).obj L))) :
    IsZero (Hgroup (power G n).left.ringCatSheaf ⊤ q L) := by
  let f := matrixMorphism G A
  let g := matrixMorphism G A.adjugate
  let d := CategoryTheory.Limits.Pi.map (fun _ : Fin n => (𝟙 G : G ⟶ G) ^ A.det)
  have fg : f ≫ g = d := (matrixMorphism_adjugate G n A).1.trans (matrixMorphism_scalar G n A.det)
  have gf : g ≫ f = d := (matrixMorphism_adjugate G n A).2.trans (matrixMorphism_scalar G n A.det)
  have eqLeft {X Y Z : Over (Spec (.of K))} (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z)
      (h : a ≫ b = c) : a.left ≫ b.left = c.left := congrArg Over.Hom.left h
  have rankPower : IsFiniteLocallyFreeOfRank d.left (e^n) :=
    SemaevGeometry.ProductRank.rank_power_map _ e n rank
  have : IsFiniteLocallyFreeOfRank (g.left ≫ f.left) (e^n) := (eqLeft g f d gf).symm ▸ rankPower
  have : IsSeparated (g.left ≫ (power G n).hom) := by
    rw [Over.w g]
    infer_instance
  have : IsSeparated g.left := IsSeparated.of_comp g.left (power G n).hom
  have hinv : ((e^n : ℕ) : K) ≠ 0 := by simpa only [Nat.cast_pow] using pow_ne_zero n he
  obtain ⟨eUnit, eqUnit⟩ := SemaevGeometry.StacksCohomology.isUnit_global_rank_of_ne_zero_in_field
    (power G n).hom (e^n) hinv
  exact SemaevGeometry.StacksCohomology.isZero_Hgroup_of_commuting_factor_pullback f.left g.left
    ((eqLeft f g d fg).trans (eqLeft g f d gf).symm) eUnit eqUnit L q upstairs

end SemaevGeometry.SchemeFibre

#print axioms SemaevGeometry.SchemeFibre.isZero_Hgroup_of_matrix_pullback
