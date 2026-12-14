module

public import SemaevStacksSignedZeroSupport
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral

/-! A nonzero face polynomial gives a regular section on the integral product. -/

public section

namespace SemaevGeometry.SchemeFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SemaevLastFall
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The normalized evaluation law gives the regular section needed in
the Cartier exact sequence. -/
theorem isRegularSection_of_normalized_projectiveEvaluation
    {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n : ℕ}
    (E : Over (Spec (.of K))) [GrpObj E] [IsCommMonObj E]
    (points : Additive ((𝟙_ (Over (Spec (.of K)))) ⟶ E) ≃+ W.Point)
    {X : Scheme.{u}} [IsIntegral X] (g : (power E n).left ⟶ X) (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (p : MvPolynomial (Fin n) K) (d : ℕ) (nonzero : p ≠ 0)
    (evaluation : ∀ P : (𝟙_ (Over (Spec (.of K)))) ⟶ power E n,
      let pairs := fun i => semaevProjectivePair
        (pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin n => E) i))))
      pullbackGlobalSections (P.left ≫ g) L (s.eval (op ⊤)) = 0 ↔
        MvPolynomial.eval (Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2))
          (multihomogenize d p) = 0) :
    IsRegularSection X.sheaf.obj X.ringCatSheaf.property s :=
  isRegularSection_of_eval_top_ne_zero L s
    (section_ne_zero_of_normalized_projectiveEvaluation E points g L (s.eval (op ⊤))
      p d nonzero evaluation)

end SemaevGeometry.SchemeFibre

#print axioms SemaevGeometry.SchemeFibre.isRegularSection_of_normalized_projectiveEvaluation
