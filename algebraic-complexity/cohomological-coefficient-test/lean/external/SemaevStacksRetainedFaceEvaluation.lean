module

public import SemaevStacksMixedEvaluation
public import SemaevStacksRetainedMonomials
public import SemaevStacksSectionEvaluation

/-! Evaluation of the retained source on the categorical projective product. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SemaevGeometry.Abscissa SemaevGeometry.SchemeFibre SemaevLastFall
open scoped CategoryTheory.MonObj MonoidalCategory Classical

universe u

attribute [local instance] strictModules

variable {K σ : Type u} [Field K] [Fintype σ]
variable {selected tested : Finset σ} {j : ℕ}

/-- The homogeneous section representing the frozen leading face of the source. -/
@[expose] def retainedFaceSectionHom (p : MvPolynomial σ K) (included : tested ⊆ selected)
    (axes : Fin j ≃ SliceExterior (selected \ tested)) (d : ℕ) (i : SliceExterior selected) :
    𝟙_ (foldProduct (coefficientLine K) j).left.Modules ⟶ homogeneousProductTwist K j d :=
  mixedWeightedSection (retainedCoordinateOrder included axes) d i
    (p.support.filter (onFrozenSourceFace selected tested d)).attach
    (fun v => p.coeff v.val) (fun v => retainedMonomialFactors axes v.val)

set_option backward.isDefEq.respectTransparency false in
/-- The section used by the cohomology map evaluates as the homogenized face. -/
theorem retainedFaceSection_pullback_eq_zero_iff [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (p : MvPolynomial σ K) (included : tested ⊆ selected)
    (axes : Fin j ≃ SliceExterior (selected \ tested)) (d : ℕ) (i : SliceExterior selected)
    (fits : ∀ v ∈ p.support, ∀ a, v a ≤ d)
    (P : (𝟙_ (Over (Spec (.of K)))) ⟶ power (curveOverBase W.a₄ W.a₆) j) :
    letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
    let z (a : Fin j) := semaevProjectivePair (pointAbscissa ((weierstrassAbelianPointAddEquiv W h₁ h₂ h₃).symm
      (Additive.ofMul (P ≫ Pi.π (fun _ : Fin j => curveOverBase W.a₄ W.a₆) a))))
    let g := (CategoryTheory.Limits.Pi.map (fun _ : Fin j => abscissaProjectiveOver W.a₄ W.a₆)).left
    let φ := (powerIsoFold (coefficientLine K) j).hom.left
    let L := homogeneousProductTwist K j d
    let M := (Scheme.Modules.pullback φ).obj L
    let s := M.unitHomEquiv (pullbackSectionHom φ L (retainedFaceSectionHom p included axes d i))
    pullbackGlobalSections (P.left ≫ g) M (s.eval (op ⊤)) = 0 ↔
      homogeneousEval d z (MvPolynomial.rename axes.symm (frozenLeadingFace p (selected \ tested) d)) = 0 := by
  dsimp only
  let g := (CategoryTheory.Limits.Pi.map (fun _ : Fin j => abscissaProjectiveOver W.a₄ W.a₆)).left
  let φ := (powerIsoFold (coefficientLine K) j).hom.left
  let L := homogeneousProductTwist K j d
  let s := retainedFaceSectionHom p included axes d i
  have comp : (P.left ≫ g) ≫ φ = (P.left ≫ (abscissaPowerToFold W.a₄ W.a₆ j).left) := by
    change (P.left ≫ g) ≫ φ = P.left ≫ g ≫ φ
    exact Category.assoc _ _ _
  refine (pullbackSectionHom_eval_top_eq_zero_iff (P.left ≫ g) φ L s).trans ?_
  rw [comp, ← sum_attached_homogeneousWeight_eq_frozenLeadingFace p selected tested d axes]
  exact pullback_abscissaPower_mixedWeightedSection_eq_zero_iff W h₁ h₂ h₃
    (retainedCoordinateOrder included axes) i d
    (p.support.filter (onFrozenSourceFace selected tested d)).attach (fun v => p.coeff v.val)
    (fun v a => v.val (axes a).val)
    (fun v _ a => fits v.val (Finset.mem_filter.mp v.property).1 (axes a).val) P

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.retainedFaceSection_pullback_eq_zero_iff
