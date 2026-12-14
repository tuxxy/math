module

public import SemaevStacksProjectivePointEvaluation
public import SemaevStacksProjectiveLine
public import SemaevStacksWeierstrassGroup
public import SemaevRecursiveSource
public import StacksFrontier.AlgebraicGeometry.ProjAwayChartFactor.Forward

/-! The normalized projective coordinates of the actual abscissa point. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksP1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SemaevGeometry.Abscissa SemaevLastFall
open MvPolynomial Stacks.SymmetricAway Stacks.ProjectiveSpace.CechComparison
open Stacks.AlgebraicGeometry.ProjF1DegreeOneChart (chartHomEquiv)
open Stacks.AlgebraicGeometry.ProjAwayChartFactor
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]

/-- The rational point obtained by evaluating the affine chart at the normalized coordinates. -/
def pointChartMorphism (i : Fin 2) (x : Fin 2 → K) :
    Spec (.of K) ⟶ Proj (homogeneousSubmodule (Fin 2) K) :=
  Spec.map (CommRingCat.ofHom (pointChartEval i x)) ≫
    Proj.awayι (homogeneousSubmodule (Fin 2) K) (X i)
      (X_mem_homogeneousSubmodule_one i) Nat.one_pos

abbrev pointLineGrading (K : Type u) [Field K] : ℕ → Submodule K (MvPolynomial (Fin 2) K) :=
  homogeneousSubmodule (Fin 2) K

private theorem pointChartMorphism_eq_inverse_chartHom (i : Fin 2) (x : Fin 2 → K) :
    let e := chartHomEquiv (pointLineGrading K) (X_mem_homogeneousSubmodule_one i) Nat.one_pos (Spec (.of K))
    let ρ := CommRingCat.ofHom (pointChartEval i x) ≫ (Scheme.ΓSpecIso (.of K)).inv
    (e.symm ρ).val = pointChartMorphism i x := by
  dsimp only
  rw [chartHomEquiv_symm_val, Spec.map_comp_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv_assoc, pointChartMorphism]

/-- The point from the affine chart lands in that chart. -/
theorem pointChartMorphism_preimage_basicOpen (i : Fin 2) (x : Fin 2 → K) :
    pointChartMorphism i x ⁻¹ᵁ Proj.basicOpen (pointLineGrading K) (X i) = ⊤ := by
  rw [← pointChartMorphism_eq_inverse_chartHom]
  exact ((chartHomEquiv (pointLineGrading K) (X_mem_homogeneousSubmodule_one i) Nat.one_pos
    (Spec (.of K))).symm (CommRingCat.ofHom (pointChartEval i x) ≫ (Scheme.ΓSpecIso (.of K)).inv)).property

/-- Pullback of a normalized chart fraction along the actual scheme point is evaluation. -/
theorem pointChartMorphism_appLE_mkChart (i : Fin 2) (x : Fin 2 → K) (one : x i = 1)
    (d : ℕ) (f : MvPolynomial (Fin 2) K) (hf : f ∈ pointLineGrading K d) :
    let g := pointChartMorphism i x
    let U := Proj.basicOpen (pointLineGrading K) (X i)
    (g.appLE U ⊤ (pointChartMorphism_preimage_basicOpen i x).ge).hom
      ((Proj.awayToSection (pointLineGrading K) (X i)).hom (mkChart i d f hf)) =
        (Scheme.ΓSpecIso (.of K)).inv.hom (eval x f) := by
  let e := chartHomEquiv (pointLineGrading K) (X_mem_homogeneousSubmodule_one i) Nat.one_pos (Spec (.of K))
  let ρ := CommRingCat.ofHom (pointChartEval i x) ≫ (Scheme.ΓSpecIso (.of K)).inv
  have found : e ⟨pointChartMorphism i x, pointChartMorphism_preimage_basicOpen i x⟩ = ρ :=
    (congrArg e (Subtype.ext (pointChartMorphism_eq_inverse_chartHom i x).symm)).trans (e.apply_symm_apply ρ)
  have equals := (chartHomEquiv_apply (pointLineGrading K) (X_mem_homogeneousSubmodule_one i)
    Nat.one_pos (pointChartMorphism_preimage_basicOpen i x)).symm.trans found
  change ((Proj.awayToSection (pointLineGrading K) (X i) ≫ (pointChartMorphism i x).appLE _ ⊤
    (pointChartMorphism_preimage_basicOpen i x).ge).hom) (mkChart i d f hf) = _
  rw [equals]
  change (Scheme.ΓSpecIso (.of K)).inv.hom (pointChartEval i x (mkChart i d f hf)) = _
  rw [pointChartEval_mkChart i x one d f hf]

theorem lineRationalPoint_some_eq_pointChartMorphism (x : K) :
    lineRationalPoint (some x) ≫ (gluedLineIsoProjectiveLine K).hom = pointChartMorphism 1 ![x,1] := by
  let _ := uniqueOtherFinTwo
  rw [lineRationalPoint_some, Category.assoc, gluedLineIsoProjectiveLine_finite_chart, finiteP1Chart,
    pointChartMorphism, ← Spec.map_comp_assoc]
  have h := pointChartEval_eq_evalRingHom (1 : Fin 2) ![x,1] x (fun ⟨j, hj⟩ => by
    fin_cases j
    · rfl
    · exact (hj rfl).elim)
  rw [h, ← CommRingCat.ofHom_comp]
  rfl

theorem lineRationalPoint_none_eq_pointChartMorphism :
    lineRationalPoint (none : Option K) ≫ (gluedLineIsoProjectiveLine K).hom = pointChartMorphism 0 ![1,0] := by
  let _ := uniqueNeZeroFinTwo
  rw [lineRationalPoint_none, Category.assoc, gluedLineIsoProjectiveLine_infinity_chart, infinityP1Chart,
    pointChartMorphism, ← Spec.map_comp_assoc]
  have h := pointChartEval_eq_evalRingHom (0 : Fin 2) ![1,0] (0 : K) (fun ⟨j, hj⟩ => by
    fin_cases j
    · exact (hj rfl).elim
    · rfl)
  rw [h, ← CommRingCat.ofHom_comp]
  rfl

/-- The chart containing the standard representative of a finite or infinite abscissa. -/
def normalizedPointChart (x : Option K) : Fin 2 := x.elim 0 (fun _ => 1)

/-- The represented coordinates are `(x,1)` on the finite chart and `(1,0)` at infinity. -/
def normalizedPointCoordinates (x : Option K) : Fin 2 → K :=
  ![(semaevProjectivePair x).1, (semaevProjectivePair x).2]

theorem normalizedPointCoordinates_apply_chart (x : Option K) :
    normalizedPointCoordinates x (normalizedPointChart x) = 1 := by
  cases x <;> simp [normalizedPointCoordinates, normalizedPointChart, semaevProjectivePair]

theorem lineRationalPoint_eq_normalizedPointChart (x : Option K) :
    lineRationalPoint x ≫ (gluedLineIsoProjectiveLine K).hom =
      pointChartMorphism (normalizedPointChart x) (normalizedPointCoordinates x) := by
  cases x with
  | none => simpa [normalizedPointChart, normalizedPointCoordinates, semaevProjectivePair] using
      (lineRationalPoint_none_eq_pointChartMorphism (K := K))
  | some x => simpa [normalizedPointChart, normalizedPointCoordinates, semaevProjectivePair] using
      lineRationalPoint_some_eq_pointChartMorphism x

theorem abscissa_of_weierstrassOverPoint [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    (P : (𝟙_ (Over (Spec (.of K)))) ⟶ curveOverBase W.a₄ W.a₆) :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    let p := (weierstrassAbelianPointAddEquiv W short₁ short₂ short₃).symm (Additive.ofMul P)
    P.left ≫ abscissaProjection W.a₄ W.a₆ = lineRationalPoint (pointAbscissa p) := by
  let _ := weierstrassAbelianGrpObj W short₁ short₂ short₃
  let e := weierstrassAbelianPointAddEquiv W short₁ short₂ short₃
  let p := e.symm (Additive.ofMul P)
  have h := weierstrassAbelianPointAddEquiv_abscissa W short₁ short₂ short₃ p
  change (Additive.toMul (e p)).left ≫ abscissaProjection W.a₄ W.a₆ = _ at h
  rw [show e p = Additive.ofMul P from e.apply_symm_apply _] at h
  exact h.trans (congrArg lineRationalPoint (show (W.pointEquiv p : Option _).map _ =
    pointAbscissa p by cases p <;> rfl))

theorem projectiveAbscissa_eq_normalizedPointChart [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    (P : (𝟙_ (Over (Spec (.of K)))) ⟶ curveOverBase W.a₄ W.a₆) :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    let p := (weierstrassAbelianPointAddEquiv W short₁ short₂ short₃).symm (Additive.ofMul P)
    let x := pointAbscissa p
    P.left ≫ abscissaProjection W.a₄ W.a₆ ≫ (gluedLineIsoProjectiveLine K).hom =
      pointChartMorphism (normalizedPointChart x) (normalizedPointCoordinates x) := by
  dsimp only
  exact (Category.assoc P.left (abscissaProjection W.a₄ W.a₆) (gluedLineIsoProjectiveLine K).hom).symm.trans
    ((congrArg (fun j : Spec (.of K) ⟶ gluedLine K => j ≫ (gluedLineIsoProjectiveLine K).hom)
      (abscissa_of_weierstrassOverPoint W short₁ short₂ short₃ P)).trans
      (lineRationalPoint_eq_normalizedPointChart _))

end SemaevGeometry.StacksP1

#print axioms SemaevGeometry.StacksP1.lineRationalPoint_some_eq_pointChartMorphism
#print axioms SemaevGeometry.StacksP1.lineRationalPoint_none_eq_pointChartMorphism
#print axioms SemaevGeometry.StacksP1.abscissa_of_weierstrassOverPoint
#print axioms SemaevGeometry.StacksP1.pointChartMorphism_appLE_mkChart
#print axioms SemaevGeometry.StacksP1.projectiveAbscissa_eq_normalizedPointChart
