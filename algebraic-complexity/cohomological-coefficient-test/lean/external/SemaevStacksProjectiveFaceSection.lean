module

public import SemaevStacksSignedFaceSection
public import SemaevStacksProjectivePowerIntegral
public import SemaevStacksWeierstrassGroup
public import SemaevStacksInfinityFibre

/-! Regularity and the signed-sum support cover for the concrete projective face. -/

public noncomputable section

namespace SemaevGeometry.SchemeFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SemaevGeometry.Abscissa SemaevLastFall
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]

set_option backward.isDefEq.respectTransparency false in
/-- The actual projective section is regular and has the required signed support.
The retained axes are ordered for the signed-fibre calculation. -/
theorem projectiveFaceSection_signedSupport
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    {n j : ℕ} (t : K) (frozen : Finset (Fin (n+1))) (fits : frozen.card ≤ n)
    (arity : n-frozen.card+1 = j) (axes : Fin j ≃ SliceExterior frozen)
    (L : (power (Over.mk (projectiveLineStructure K)) j).left.Modules)
    [SheafOfModules.IsInvertible (power (Over.mk (projectiveLineStructure K)) j).left.sheaf.obj
      (power (Over.mk (projectiveLineStructure K)) j).left.ringCatSheaf.property L]
    (s : L.sections)
    (evaluation :
      letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
      let E := curveOverBase W.a₄ W.a₆
      let g := (CategoryTheory.Limits.Pi.map (fun _ : Fin j => abscissaProjectiveOver W.a₄ W.a₆)).left
      let points := (weierstrassAbelianPointAddEquiv W short₁ short₂ short₃).symm
      ∀ P : (𝟙_ (Over (Spec (.of K)))) ⟶ power E j,
        let z := fun i => semaevProjectivePair (pointAbscissa
          (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin j => E) i))))
        pullbackGlobalSections (P.left ≫ g) L (s.eval (op ⊤)) = 0 ↔
          homogeneousEval (2^n) z (MvPolynomial.rename axes.symm
            (frozenLeadingFace (recursiveSemaevAt n W t) frozen (2^n))) = 0) :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    letI := weierstrassAbelian_isComm W short₁ short₂ short₃
    let E := curveOverBase W.a₄ W.a₆
    let X := (power (Over.mk (projectiveLineStructure K)) j).left
    let g := (CategoryTheory.Limits.Pi.map (fun _ : Fin j => abscissaProjectiveOver W.a₄ W.a₆)).left
    IsRegularSection X.sheaf.obj X.ringCatSheaf.property s ∧
      ∃ Q : (𝟙_ (Over (Spec (.of K)))) ⟶ E,
        ((zeroScheme X L (s.eval (op ⊤))).comap g).supportSet =
          ⋃ signs : Fin j → Bool, (signedSumFibreι E signs Q).left.ker.supportSet := by
  subst j
  let E := curveOverBase W.a₄ W.a₆
  let P := Over.mk (projectiveLineStructure K)
  let j := n-frozen.card+1
  let g : (power E j).left ⟶ (power P j).left :=
    (CategoryTheory.Limits.Pi.map (fun _ : Fin j => abscissaProjectiveOver W.a₄ W.a₆)).left
  let := weierstrassAbelianGrpObj W short₁ short₂ short₃
  let := weierstrassAbelian_isComm W short₁ short₂ short₃
  let points := (weierstrassAbelianPointAddEquiv W short₁ short₂ short₃).symm
  have : IsProper E.hom := gluedCurveStructure_isProper W.a₄ W.a₆
  have : IsSeparated E.hom := inferInstance
  have : LocallyOfFiniteType (power E j).hom := power_property E @LocallyOfFiniteType inferInstance j
  have : IsIntegral (power P j).left := projectiveLinePower_isIntegral j
  exact retainedFaceSection_signedSupport t frozen fits axes E points g L s evaluation

end SemaevGeometry.SchemeFibre

#print axioms SemaevGeometry.SchemeFibre.projectiveFaceSection_signedSupport
