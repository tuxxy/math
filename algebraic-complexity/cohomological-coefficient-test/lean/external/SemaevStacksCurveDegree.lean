module

public import SemaevStacksCurveSectionDegree
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIsoDegree

/-! Curve degree is unchanged by a ground-field automorphism. -/

public section

namespace SemaevGeometry.StacksFibreVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

set_option backward.isDefEq.respectTransparency false in
/-- An automorphism over the ground field preserves the degree of a pulled-back line bundle. -/
theorem invertibleCurveDegree_pullback_eq_of_over_aut {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (a : X ⟶ X) [IsIso a] (ha : a ≫ f = f)
    (L : X.Modules) [Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L] :
    invertibleCurveDegree K f hdim ((Scheme.Modules.pullback a).obj L) = invertibleCurveDegree K f hdim L := by
  have rank (q : ℕ) : Module.finrank K
      (cohomologyOverField K f ((Scheme.Modules.pullback a).obj L) q) =
      Module.finrank K (cohomologyOverField K f L q) := by
    exact (congrArg (fun f' => Module.finrank K
      (cohomologyOverField K f' ((Scheme.Modules.pullback a).obj L) q)) ha).symm.trans
      (finrank_cohomologyOverField_pullback K a f L q)
  simp only [invertibleCurveDegree, rank]


end SemaevGeometry.StacksFibreVanishing

#print axioms SemaevGeometry.StacksFibreVanishing.invertibleCurveDegree_pullback_eq_of_over_aut
