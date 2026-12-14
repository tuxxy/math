module

public import SemaevRectangularSlice

/-!
# Scalar extension of the rectangular coefficient test

The same labelled grid and retained exponent sets can be used over a field
extension. Extending scalars preserves every dual read and the nonzero
support of the input slice.
-/

@[expose] public section

namespace SemaevLastFall

open MvPolynomial SemaevGeometry
open scoped Classical

noncomputable section

universe u

variable {F K : Type u} [Field F] [Field K]

/-- The injective map on the labels under scalar extension. -/
def coefficientFieldEmbedding (φ : F →+* K) : F ↪ K := ⟨φ, φ.injective⟩

@[simp]
theorem coefficientFieldEmbedding_apply (φ : F →+* K) (x : F) :
    coefficientFieldEmbedding φ x = φ x := rfl

/-- Transport the independent target and ordered list of distinct grid
labels along the coefficient embedding. -/
def mapOrderedSample (φ : F →+* K) {N : ℕ} (draw : OrderedSample F N) :
    OrderedSample K N :=
  (φ draw.1, draw.2.trans (coefficientFieldEmbedding φ))

theorem sampleGrid_mapOrderedSample (φ : F →+* K) {N : ℕ} (draw : OrderedSample F N) :
    sampleGrid (mapOrderedSample φ draw) =
      (sampleGrid draw).map (coefficientFieldEmbedding φ) := by
  rw [sampleGrid, sampleGrid, Finset.map_map]
  rfl

/-- Changing coefficients commutes with specializing the Semaev target. -/
theorem map_recursiveSemaevAt (φ : F →+* K) (W : WeierstrassCurve F) (n : ℕ) (t : F) :
    MvPolynomial.map φ (recursiveSemaevAt n W t) = recursiveSemaevAt n (W.map φ) (φ t) := by
  rw [recursiveSemaevAt_eq_law, recursiveSemaevAt_eq_law, recursiveSemaev_map]
  congr 1
  · ext <;> simp
  · funext i
    induction i using Fin.lastCases <;> simp [mapSemaevPair]

section Rectangle

variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in
/-- The monic grid equation in the exterior coefficient ring is preserved
by scalar extension. -/
theorem map_sliceMonicGrid (φ : F →+* K) (grid : Finset F) (selected : Finset σ) :
    (sliceMonicGrid grid selected).map (MvPolynomial.map φ) =
      sliceMonicGrid (grid.map (coefficientFieldEmbedding φ)) selected := by
  have constants :
      (MvPolynomial.map (σ := SliceExterior selected) φ).comp C =
        (C : K →+* MvPolynomial (SliceExterior selected) K).comp φ := by
    ext c
    simp
  unfold sliceMonicGrid
  rw [Polynomial.map_map, constants, ← Polynomial.map_map]
  congr 1
  rw [Polynomial.map_prod, Finset.prod_map]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    coefficientFieldEmbedding_apply]

private theorem map_gridPair_of_injective {R S : Type*} [CommRing R] [Nontrivial R]
    [CommRing S] [Nontrivial S] (φ : R →+* S) (injective : Function.Injective φ)
    (g p q : Polynomial R) (monic : g.Monic) :
    φ (gridPair g p q) = gridPair (g.map φ) (p.map φ) (q.map φ) := by
  unfold gridPair
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φ monic, Polynomial.map_mul,
    Polynomial.natDegree_map_eq_of_injective injective]

omit [Fintype σ] in
private theorem map_sliceGridPair (φ : F →+* K) (grid : Finset F)
    (selected : Finset σ) (a b : ℕ) :
    MvPolynomial.map φ
        (gridPair (sliceMonicGrid grid selected) (Polynomial.X^a) (Polynomial.X^b)) =
      gridPair (sliceMonicGrid (grid.map (coefficientFieldEmbedding φ)) selected)
        (Polynomial.X^a) (Polynomial.X^b) := by
  rw [map_gridPair_of_injective (MvPolynomial.map φ) (MvPolynomial.map_injective _ φ.injective)
    _ _ _ (sliceMonicGrid_monic grid selected), map_sliceMonicGrid]
  simp only [Polynomial.map_pow, Polynomial.map_X]

private theorem map_sliceExteriorTerm (φ : F →+* K) (p : MvPolynomial σ F)
    (selected : Finset σ) (e : σ →₀ ℕ) :
    MvPolynomial.map φ (sliceExteriorTerm selected p e) =
      sliceExteriorTerm selected (MvPolynomial.map φ p) e := by
  simp only [sliceExteriorTerm, MvPolynomial.map_monomial, MvPolynomial.coeff_map]

/-- Every angular dual read over the extended field is the scalar image
of the original read. The tested and frozen index sets are unchanged. -/
theorem map_retainedBoxDualRead (φ : F →+* K) (grid : Finset F)
    (q source : MvPolynomial σ F) (selected tested : Finset σ) (cutoff d : ℕ)
    (j : SliceAngular tested → ℕ) :
    MvPolynomial.map φ (retainedBoxDualRead grid q source selected tested cutoff d j) =
      retainedBoxDualRead (grid.map (coefficientFieldEmbedding φ))
        (MvPolynomial.map φ q) (MvPolynomial.map φ source) selected tested cutoff d j := by
  unfold retainedBoxDualRead
  simp only [MvPolynomial.support_map_of_injective _ φ.injective, map_sum, map_mul, map_prod,
    map_sliceExteriorTerm, map_sliceGridPair]

/-- The exact same high box vanishes before and after scalar extension.
Its width is preserved by the image grid, and the exterior coefficients
are the scalar images of the original ones. -/
theorem retainedBoxDualRead_vanishes_iff_scalarExtension (φ : F →+* K)
    (grid : Finset F) (q source : MvPolynomial σ F) (selected tested : Finset σ) (cutoff d : ℕ) :
    (∀ j : SliceAngular tested → ℕ,
      (∀ i, j i < grid.card-(cutoff+1+d)) →
      retainedBoxDualRead grid q source selected tested cutoff d j = 0) ↔
    ∀ j : SliceAngular tested → ℕ,
      (∀ i, j i < (grid.map (coefficientFieldEmbedding φ)).card-(cutoff+1+d)) →
      retainedBoxDualRead (grid.map (coefficientFieldEmbedding φ))
        (MvPolynomial.map φ q) (MvPolynomial.map φ source) selected tested cutoff d j = 0 := by
  simp only [Finset.card_map, ← map_retainedBoxDualRead]
  constructor
  · intro vanish j fits
    rw [vanish j fits, map_zero]
  · intro vanish j fits
    exact (MvPolynomial.map_injective _ φ.injective) (by simpa only [map_zero] using vanish j fits)

end Rectangle

/-- Only this family of extension-field rectangles is needed. The grid,
target and multiplier are transported from the base field, and the
normality and exponent bounds are those of the original draw. -/
def PaperRectangularImageTest [DecidableEq F] (φ : F →+* K)
    (W : WeierstrassCurve.Affine F) (n : ℕ) : Prop :=
  ∀ (draw : OrderedSample F (paperGridSize (n+1))) (q : MvPolynomial (Fin (n+1)) F),
    (∀ i, q.degreeOf i < (sampleGrid draw).card) →
    ∀ selected tested : Finset (Fin (n+1)), tested ⊆ selected →
      selected.card = paperMaskCount (n+1)+1 →
      tested.card ≤ paperMaskCount (n+1) → tested.Nonempty →
      (∀ j : SliceAngular tested → ℕ,
        (∀ i, j i < (sampleGrid draw).card -
          (paperMaskCutoff (n+1)+1+paperSourceDegree (n+1))) →
        retainedBoxDualRead ((sampleGrid draw).map (coefficientFieldEmbedding φ))
          (MvPolynomial.map φ q) (recursiveSemaevAt n (W.map φ) (φ draw.1))
          selected tested (paperMaskCutoff (n+1)) (paperSourceDegree (n+1)) j = 0) →
      ¬ (q.support.filter (onMultiplierSlice selected tested (paperMaskCutoff (n+1)))).Nonempty

/-- Scalar extension on the images gives an equivalent test, even when
no injectivity claim has been made on other grids in the extension. -/
theorem paperRectangularInjectivity_iff_imageTest [DecidableEq F] (φ : F →+* K)
    (W : WeierstrassCurve.Affine F) (n : ℕ) :
    PaperRectangularInjectivity W n ↔ PaperRectangularImageTest φ W n := by
  have transfer (draw : OrderedSample F (paperGridSize (n+1)))
      (q : MvPolynomial (Fin (n+1)) F) (selected tested : Finset (Fin (n+1))) :=
    retainedBoxDualRead_vanishes_iff_scalarExtension φ (sampleGrid draw)
      q (recursiveSemaevAt n W draw.1) selected tested
      (paperMaskCutoff (n+1)) (paperSourceDegree (n+1))
  constructor
  · intro base draw q normal selected tested included card many active vanish
    apply base draw q normal selected tested included card many active
    apply (transfer draw q selected tested).mpr
    simpa only [Finset.card_map, map_recursiveSemaevAt] using vanish
  · intro image draw q normal selected tested included card many active vanish
    apply image draw q normal selected tested included card many active
    simpa only [Finset.card_map, map_recursiveSemaevAt] using
      (transfer draw q selected tested).mp vanish

/-- The extension-field injectivity assertion descends to the base field.
It is used only at the scalar images of the original draw and multiplier. -/
theorem paperRectangularInjectivity_descend [DecidableEq F] [DecidableEq K] (φ : F →+* K)
    (W : WeierstrassCurve.Affine F) (n : ℕ)
    (extended : PaperRectangularInjectivity (W.map φ) n) :
    PaperRectangularInjectivity W n := by
  apply (paperRectangularInjectivity_iff_imageTest φ W n).mpr
  intro draw q normal selected tested included card many active vanish
  let drawK := mapOrderedSample φ draw
  let qK := MvPolynomial.map φ q
  have sameCard : (sampleGrid drawK).card = (sampleGrid draw).card := by
    rw [show sampleGrid drawK = _ from sampleGrid_mapOrderedSample φ draw, Finset.card_map]
  have normalK (i : Fin (n+1)) : qK.degreeOf i < (sampleGrid drawK).card := by
    rw [sameCard]
    simpa only [qK, degreeOf_def, degrees_map_of_injective _ φ.injective] using normal i
  have vanishK (j : SliceAngular tested → ℕ)
      (fits : ∀ i, j i < (sampleGrid drawK).card-
        (paperMaskCutoff (n+1)+1+paperSourceDegree (n+1))) :
      retainedBoxDualRead (sampleGrid drawK) qK (recursiveSemaevAt n (W.map φ) drawK.1)
        selected tested (paperMaskCutoff (n+1)) (paperSourceDegree (n+1)) j = 0 := by
    change retainedBoxDualRead (sampleGrid (mapOrderedSample φ draw)) (MvPolynomial.map φ q)
      (recursiveSemaevAt n (W.map φ) (φ draw.1))
      selected tested (paperMaskCutoff (n+1)) (paperSourceDegree (n+1)) j = 0
    rw [sampleGrid_mapOrderedSample]
    exact vanish j (fun i => by simpa only [sameCard] using fits i)
  simpa only [qK, MvPolynomial.support_map_of_injective _ φ.injective] using
    extended drawK qK normalK selected tested included card many active vanishK

/-- In particular, injectivity over an algebraic closure suffices for the
paper's rectangle over the original coefficient field. -/
theorem paperRectangularInjectivity_descend_algebraicClosure [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (n : ℕ)
    (extended : PaperRectangularInjectivity (W.map (algebraMap F (AlgebraicClosure F))) n) :
    PaperRectangularInjectivity W n :=
  paperRectangularInjectivity_descend (algebraMap F (AlgebraicClosure F)) W n extended

end

end SemaevLastFall
