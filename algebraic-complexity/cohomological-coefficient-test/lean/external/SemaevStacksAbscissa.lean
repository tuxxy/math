module

public import SemaevAbscissa
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.FieldTarget
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.LocalAtTarget

/-!
# The rank of the glued abscissa cover

Both chart algebras are free on two generators over the corresponding chart
of the line. Locality on the target gives the rank of the glued morphism.
-/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry Stacks.Morphisms Polynomial

universe u

variable {R : Type u} [CommRing R] [Nontrivial R]

/-- The affine projection of a quadratic chart is finite locally free of rank two. -/
theorem chartProjection_rank_two (rhs : R[X]) :
    IsFiniteLocallyFreeOfRank (chartProjection rhs) 2 := by
  rw [chartProjection_eq_specMap]
  exact (isFiniteLocallyFreeOfRank_specMap_iff_module R[X] (AbscissaChart rhs) 2).mpr
    (Module.isFiniteLocallyFreeOfRank_of_basis (abscissaBasis rhs))

/-- The glued abscissa projection is finite locally free of rank two. -/
theorem abscissaProjection_rank_two (a b : R) :
    IsFiniteLocallyFreeOfRank (abscissaProjection a b) 2 :=
  abscissaProjection_of_charts (IsFiniteLocallyFreeOfRank.property 2) a b
    (chartProjection_rank_two _) (chartProjection_rank_two _)

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.chartProjection_rank_two
#print axioms SemaevGeometry.Abscissa.abscissaProjection_rank_two
