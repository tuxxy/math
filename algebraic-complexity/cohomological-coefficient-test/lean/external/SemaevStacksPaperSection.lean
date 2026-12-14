module

public import SemaevStacksPaperCoordinates
public import SemaevStacksRetainedFaceEvaluation
public import SemaevStacksRetainedCohomologyDescent
public import SemaevStacksMixedSignedTwists
public import SemaevStacksProjectiveFaceSection
public import SemaevStacksProjectiveDivisorVanishing
public import SemaevStacksSectionMapDescent
public import SemaevStacksAbscissaProjectiveRank
public import SemaevStacksCurveEtaleRank
public import SemaevStacksWeierstrassOrigin

/-! Injectivity of multiplication by the actual retained Semaev section. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.SheafOfModules (pullbackPicardClass)
open SemaevGeometry.Abscissa SemaevGeometry.SchemeFibre SemaevGeometry.StacksFibreVanishing
open SemaevGeometry.StacksPicardDiagonal SemaevLastFall
open scoped CategoryTheory.MonObj MonoidalCategory Classical

attribute [local instance] MvPolynomial.gradedAlgebra strictModules
attribute [local instance] gluedCurveStructure_isProper gluedCurveStructure_flat
  gluedCurveStructure_universallyOpen

variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- Multiplication by a retained leading face is injective on the tested cohomology. -/
theorem injective_Hgroup_map_paperRetainedSection
    {p : ℕ} [Fact p.Prime] [CharP K p] (two : (2 : ZMod p) ≠ 0)
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (cube : letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
      Stacks.Groupoids.HasTheoremOfTheCube (curveOverBase W.a₄ W.a₆))
    (dim : topologicalKrullDim (curveOverBase W.a₄ W.a₆).left ≤ 1)
    (degreeOne :
      letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
      let E := curveOverBase W.a₄ W.a₆
      let _ : IsProper E.hom := gluedCurveStructure_isProper W.a₄ W.a₆
      let o : (𝟙_ (Over (Spec (.of K)))) ⟶ E := 1
      let _ := weierstrassAbelian_one_isEffectiveCartier W h₁ h₂ h₃
      @invertibleCurveDegree K _ E.left E.hom _ dim (Stacks.Divisors.invertibleSheaf' o.left.ker)
        (Stacks.Divisors.invertibleSheaf_isInvertible o.left.ker) = 1)
    (abscissaClass :
      letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
      let E := curveOverBase W.a₄ W.a₆
      let o : (𝟙_ (Over (Spec (.of K)))) ⟶ E := 1
      let _ := weierstrassAbelian_one_isEffectiveCartier W h₁ h₂ h₃
      pullbackPicardClass (abscissaProjectiveOver W.a₄ W.a₆).left (twistingSheaf (polyGrading K 1) 1)
        (StacksProjectiveTwist.isInvertible_twistingSheaf K 1 1) =
          (2 : ℤ) • Stacks.Divisors.picardClass o.left.ker)
    (n : ℕ) (large : 4 ≤ n+1) (t : K)
    (selected tested : Finset (Fin (n+1))) (included : tested ⊆ selected)
    (size : selected.card = paperMaskCount (n+1)+1)
    (testedBound : tested.card ≤ paperMaskCount (n+1)) (active : tested.Nonempty)
    (i : SliceExterior selected) :
    let k := tested.card
    let j := k + paperSliceFreeExterior n + 1
    let b := paperMaskCutoff (n+1)
    let d := paperSourceDegree (n+1)
    let a := paperGridSize (n+1) - (b+1+d) - 1
    let axes := paperSignedRetainedAxes large included size
    let Z := foldProduct (coefficientLine K) j
    Function.Injective ((Hfunctor Z.left.ringCatSheaf ⊤ k).map
      (retainedSectionMultiply (recursiveSemaevAt n W t) included axes a b d i)) := by
  let := weierstrassAbelianGrpObj W h₁ h₂ h₃
  let := weierstrassAbelian_isComm W h₁ h₂ h₃
  let := weierstrassAbelian_isAbelianVariety W h₁ h₂ h₃
  let := weierstrassAbelian_one_isClosedImmersion W h₁ h₂ h₃
  let P := coefficientLine K
  let E := curveOverBase W.a₄ W.a₆
  let _ : IsCurve K E.hom := gluedCurve_isCurve W.a₄ W.a₆
  let f := abscissaProjectiveOver W.a₄ W.a₆
  let origin := weierstrassAbelian_one_isEffectiveCartier W h₁ h₂ h₃
  have : IsProper P.hom := projectiveLineStructure_isProper K
  let k := tested.card
  let m := paperSliceFreeExterior n
  let j := k + m + 1
  let b := paperMaskCutoff (n+1)
  let d := 2^n
  let a := paperGridSize (n+1) - (b+1+d) - 1
  let A : ℤ := (a : ℤ) + 2
  let B : ℤ := ((b+d : ℕ) : ℤ)
  let frozen := @sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) selected tested
  have frozen_eq : frozen = selected \ tested := by
    ext x
    simp only [frozen, Finset.mem_sdiff]
  let axes := paperSignedRetainedAxes large included size
  let e := retainedCoordinateOrder included axes
  let source := recursiveSemaevAt n W t
  let F := mixedFactors K e (a+d) b
  let G := mixedFactors K e a (b+d)
  let angular := Fintype.equivFinOfCardEq (Fintype.card_coe tested)
  let exterior := Fintype.equivFinOfCardEq (card_paperSliceExterior large selected size)
  have order : e = mixedSignedOrder angular exterior := paperSignedRetainedAxes_comp large included size
  have kpos : 0 < k := Finset.card_pos.mpr active
  have inequality : (k : ℤ) * B < ((m : ℤ)+1) * A := by
    have d_eq : paperSourceDegree (n+1) = d := rfl
    simpa only [A, B, a, b, m, d_eq, paperSliceFreeExterior, Nat.cast_add] using
      paperRectangularSlice_signedComponent_inequality (n+1) k large kpos testedBound
  have arity : n-frozen.card+1 = j := by
    rw [frozen_eq]
    exact congrArg (·+1) (paperSlice_remaining_sourceArity large included size)
  have frozenFits : frozen.card ≤ n := by
    rw [frozen_eq]
    exact paperSlice_frozen_fits large (tested := tested) size
  have fits (v : Fin (n+1) →₀ ℕ) (hv : v ∈ source.support) (a₀ : Fin (n+1)) : v a₀ ≤ d :=
    (MvPolynomial.le_degreeOf_of_mem_support a₀ hv).trans (recursiveSemaevAt_degreeOf_le n W t a₀)
  let Z := foldProduct P j
  let X := (power P j).left
  let φ : X ⟶ Z.left := (powerIsoFold P j).hom.left
  have : IsIso φ := (Over.forget (Spec (.of K))).map_isIso (powerIsoFold P j).hom
  let L := homogeneousProductTwist K j d
  let M := foldBox P F
  let N := foldBox P G
  let L' := (Scheme.Modules.pullback φ).obj L
  let M' := (Scheme.Modules.pullback φ).obj M
  let s := retainedFaceSectionHom source included axes d i
  let s' := L'.unitHomEquiv (pullbackSectionHom φ L s)
  let invM := isInvertible_foldBox P j F (fun i => StacksProjectiveTwist.isInvertible_twistingSheaf K 1 _)
  let invN := isInvertible_foldBox P j G (fun i => StacksProjectiveTwist.isInvertible_twistingSheaf K 1 _)
  let invL := isInvertible_foldBox P j (fun _ => twistingSheaf (polyGrading K 1) (d : ℤ))
    (fun _ => StacksProjectiveTwist.isInvertible_twistingSheaf K 1 _)
  let mQC : M.IsQuasicoherent := quasicoherent_of_invertible M invM
  let nQC : N.IsQuasicoherent := quasicoherent_of_invertible N invN
  let invM' := isInvertible_pullback φ M invM
  let invL' := isInvertible_pullback φ L invL
  let _ : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L' :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp invL'
  obtain ⟨regular, Q, support⟩ := projectiveFaceSection_signedSupport W h₁ h₂ h₃ t
    frozen frozenFits arity axes L' s'
    (retainedFaceSection_pullback_eq_zero_iff W h₁ h₂ h₃ source included axes d i fits)
  let signedTargetIso : M ⊗ L ≅ foldBox P (signedProjectiveTwist K k m A B) := by
    dsimp only [M, F]
    rw [order]
    exact foldMixedSignedTensorIso angular exterior a b d
  let comparison := pullbackSectionTensorIso φ M L _ signedTargetIso
  have mapInjective := injective_Hgroup_map_projective_section_mul (k := k) (m := m) E cube two
    (weierstrass_zpow_rank_ne_zero W h₁ h₂ h₃) origin dim degreeOne f
    (abscissaToProjectiveLine_rank_two W.a₄ W.a₆) abscissaClass A B (by positivity) inequality
    Q L' M' (hL := invL') (hM := invM') s' regular comparison
    (fun x hx => Set.mem_iUnion.mp (support ▸ hx))
    (q := k-1) (by omega)
  exact injective_Hgroup_map_retainedSectionMultiply_of_pullback_value
    source included axes a b d i φ mQC nQC (Nat.sub_add_cancel kpos) mapInjective

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.injective_Hgroup_map_paperRetainedSection
