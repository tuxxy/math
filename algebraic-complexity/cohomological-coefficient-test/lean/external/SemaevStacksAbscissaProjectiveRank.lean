module

public import SemaevStacksAbscissa
public import SemaevStacksInfinityFibre

/-! Rank two for the abscissa map with the projective model as target. -/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory Stacks.Morphisms

universe u

variable {K : Type u} [Field K]

theorem abscissaToProjectiveLine_rank_two (a b : K) :
    IsFiniteLocallyFreeOfRank (abscissaToProjectiveLine a b) 2 := by
  change IsFiniteLocallyFreeOfRank (abscissaProjection a b ≫ (gluedLineIsoProjectiveLine K).hom) 2
  exact isFiniteLocallyFreeOfRank_postcomp (gluedLineIsoProjectiveLine K) (abscissaProjection a b)
    (abscissaProjection_rank_two a b)

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.abscissaToProjectiveLine_rank_two
