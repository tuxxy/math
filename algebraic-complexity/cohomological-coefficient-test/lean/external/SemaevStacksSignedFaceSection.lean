module

public import SemaevStacksSignedFace
public import SemaevStacksProjectiveSectionRegularity

/-! Construction of the signed support cover of the actual retained face. -/

public noncomputable section

namespace SemaevGeometry.SchemeFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SemaevLastFall
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The projective section produced by a retained face is regular, and its
pullback has the signed fibres for a lift of the finite target as its support. -/
theorem retainedFaceSection_signedSupport
    {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n : ℕ} (t : K)
    (frozen : Finset (Fin (n+1))) (fits : frozen.card ≤ n)
    (axes : Fin (n-frozen.card+1) ≃ SliceExterior frozen)
    (E : Over (Spec (.of K))) [GrpObj E] [IsCommMonObj E] [IsSeparated E.hom]
    [LocallyOfFiniteType (power E (n-frozen.card+1)).hom]
    (points : Additive ((𝟙_ (Over (Spec (.of K)))) ⟶ E) ≃+ W.Point)
    {X : Scheme.{u}} [IsIntegral X] (g : (power E (n-frozen.card+1)).left ⟶ X)
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections)
    (evaluation : ∀ P : (𝟙_ (Over (Spec (.of K)))) ⟶ power E (n-frozen.card+1),
      let pairs := fun i => semaevProjectivePair (pointAbscissa
        (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n-frozen.card+1) => E) i))))
      pullbackGlobalSections (P.left ≫ g) L (s.eval (op ⊤)) = 0 ↔
        homogeneousEval (2^n) pairs (MvPolynomial.rename axes.symm
          (frozenLeadingFace (recursiveSemaevAt n W t) frozen (2^n))) = 0) :
    IsRegularSection X.sheaf.obj X.ringCatSheaf.property s ∧
      ∃ Q : (𝟙_ (Over (Spec (.of K)))) ⟶ E,
        ((zeroScheme X L (s.eval (op ⊤))).comap g).supportSet =
          ⋃ signs : Fin (n-frozen.card+1) → Bool, (signedSumFibreι E signs Q).left.ker.supportSet := by
  constructor
  · refine isRegularSection_of_normalized_projectiveEvaluation E points g L s
      (MvPolynomial.rename axes.symm (frozenLeadingFace (recursiveSemaevAt n W t) frozen (2^n)))
      (2^n) (rename_frozenLeadingFace_recursiveSemaev_ne_zero t frozen axes) ?_
    intro P
    let z := fun i => semaevProjectivePair (pointAbscissa
      (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n-frozen.card+1) => E) i))))
    let source := MvPolynomial.rename axes.symm
      (frozenLeadingFace (recursiveSemaevAt n W t) frozen (2^n))
    exact (evaluation P).trans (Iff.of_eq (congrArg (· = (0 : K))
      (eval_multihomogenize (2^n) z source).symm))
  · obtain ⟨q, target⟩ := pointAbscissaSurjective (W := W) (some t)
    let Q : (𝟙_ (Over (Spec (.of K)))) ⟶ E := Additive.toMul (points.symm q)
    have liftTarget : pointAbscissa (points (Additive.ofMul Q)) = some t := by
      change pointAbscissa (points (points.symm q)) = some t
      rw [AddEquiv.apply_symm_apply, target]
    refine ⟨Q, supportSet_zeroScheme_comap_eq_signedSumFibres_pow_normalized E points Q t
      liftTarget g L (s.eval (op ⊤)) (2^frozen.card) (by positivity) ?_⟩
    intro P
    let R (i : Fin (n-frozen.card+1)) := points (Additive.ofMul
      (P ≫ Pi.π (fun _ : Fin (n-frozen.card+1) => E) i))
    have degree : 2^frozen.card * 2^(n-frozen.card) = (2 : ℕ)^n := by
      rw [← pow_add, Nat.add_sub_of_le fits]
    let z := fun i => semaevProjectivePair (pointAbscissa (R i))
    let source := (recursiveSemaevAt (n-frozen.card) W t)^(2^frozen.card)
    have evaluationEq := (eval_multihomogenize (2^frozen.card * 2^(n-frozen.card)) z source).trans
      (congrArg (fun d => homogeneousEval d z source) degree)
    exact (evaluation P).trans ((homogeneousEval_frozenLeadingFace_zero_iff t frozen fits axes R q target).trans
      (Iff.of_eq (congrArg (· = (0 : K)) evaluationEq.symm)))

end SemaevGeometry.SchemeFibre

#print axioms SemaevGeometry.SchemeFibre.retainedFaceSection_signedSupport
