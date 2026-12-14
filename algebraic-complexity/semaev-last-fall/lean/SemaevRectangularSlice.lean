module

public import SemaevMaskSlice
public import SemaevGeometry

/-!
# Rectangular form of the retained coefficient test

The tested coordinates are reduced modulo the monic grid polynomial.
Coefficients remain polynomials in the exterior variables. The frozen
coordinates are read at the prescribed multiplier and source degrees.
-/

@[expose] public section

namespace SemaevLastFall

open MvPolynomial SemaevGeometry
open scoped Classical

noncomputable section

variable {F σ : Type*} [Field F] [Fintype σ] [DecidableEq F]

abbrev SliceAngular (tested : Finset σ) := {i : σ // i ∈ tested}

abbrev SliceExterior (selected : Finset σ) := {i : σ // i ∉ selected}

omit [Fintype σ] in
/-- The retained axes consist of the tested axes and the axes outside the selection. -/
def retainedAxisEquiv {selected tested : Finset σ} (included : tested ⊆ selected) :
    SliceAngular tested ⊕ SliceExterior selected ≃ SliceExterior (selected \ tested) where
  toFun
    | .inl i => ⟨i.val, fun h => (Finset.mem_sdiff.mp h).2 i.property⟩
    | .inr i => ⟨i.val, fun h => i.property (Finset.mem_sdiff.mp h).1⟩
  invFun i := if h : i.val ∈ tested then .inl ⟨i.val, h⟩ else
    .inr ⟨i.val, fun hselected => i.property (Finset.mem_sdiff.mpr ⟨hselected, h⟩)⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.property]
    | inr i =>
      have h : i.val ∉ tested := fun h => i.property (included h)
      simp [h]
  right_inv i := by
    by_cases h : i.val ∈ tested <;> simp [h]

omit [Fintype σ] in
@[simp] theorem retainedAxisEquiv_inl_val {selected tested : Finset σ}
    (included : tested ⊆ selected) (i : SliceAngular tested) :
    (retainedAxisEquiv included (.inl i)).val = i.val := rfl

omit [Fintype σ] in
@[simp] theorem retainedAxisEquiv_inr_val {selected tested : Finset σ}
    (included : tested ⊆ selected) (i : SliceExterior selected) :
    (retainedAxisEquiv included (.inr i)).val = i.val := rfl

/-- Restrict an exponent to the exterior coordinates. -/
def sliceExteriorExponent (selected : Finset σ) (u : σ →₀ ℕ) :
    SliceExterior selected →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => u i)

@[simp]
theorem sliceExteriorExponent_apply (selected : Finset σ) (u : σ →₀ ℕ)
    (i : SliceExterior selected) : sliceExteriorExponent selected u i = u i := rfl

omit [Fintype σ] [DecidableEq F] in
/-- The grid equation with coefficients embedded in the exterior ring. -/
def sliceMonicGrid (grid : Finset F) (selected : Finset σ) :
    Polynomial (MvPolynomial (SliceExterior selected) F) :=
  (∏ x ∈ grid, (Polynomial.X - Polynomial.C x)).map C

omit [Fintype σ] [DecidableEq F] in
theorem sliceMonicGrid_monic (grid : Finset F) (selected : Finset σ) :
    (sliceMonicGrid grid selected).Monic :=
  (Polynomial.monic_prod_X_sub_C id grid).map C

omit [Fintype σ] [DecidableEq F] in
@[simp]
theorem sliceMonicGrid_natDegree (grid : Finset F) (selected : Finset σ) :
    (sliceMonicGrid grid selected).natDegree = grid.card := by
  rw [sliceMonicGrid, Polynomial.natDegree_map_eq_of_injective (C_injective (SliceExterior selected) F)]
  exact Polynomial.natDegree_finsetProd_X_sub_C_eq_card _ id

omit [Fintype σ] in
private theorem sliceMonicGrid_remainder_coeff (grid : Finset F) (selected : Finset σ)
    (e a : ℕ) :
    ((Polynomial.X^e %ₘ sliceMonicGrid grid selected).coeff a) =
      C ((gridPower grid e).coeff a) := by
  have monic : (∏ y ∈ grid, (Polynomial.X - Polynomial.C y)).Monic :=
    Polynomial.monic_prod_X_sub_C id grid
  rw [gridPower_eq_modByMonic, ← Polynomial.coeff_map, Polynomial.map_modByMonic _ monic]
  simp [sliceMonicGrid]

/-- One retained term represented in the exterior coefficient ring. -/
def sliceExteriorTerm (selected : Finset σ) (p : MvPolynomial σ F) (u : σ →₀ ℕ) :
    MvPolynomial (SliceExterior selected) F :=
  monomial (sliceExteriorExponent selected u) (p.coeff u)

/-- The actual monic-remainder array, with the angular and exterior
coordinates separated and the frozen source axes at degree `d`. -/
def retainedBoxCoefficients (grid : Finset F) (q source : MvPolynomial σ F)
    (selected tested : Finset σ) (cutoff d : ℕ)
    (a : SliceAngular tested → Fin (sliceMonicGrid grid selected).natDegree) :
    MvPolynomial (SliceExterior selected) F :=
  angularRemainderCoeffs (sliceMonicGrid grid selected)
    (q.support.filter (onMultiplierSlice selected tested cutoff) ×ˢ
      source.support.filter (onFrozenSourceFace selected tested d))
    (fun uv (i : SliceAngular tested) => uv.1 i + uv.2 i)
    (fun uv => sliceExteriorTerm selected q uv.1 * sliceExteriorTerm selected source uv.2) a

/-- The dual read of the same array after moving multiplication by the
source to the angular test functions. -/
def retainedBoxDualRead (grid : Finset F) (q source : MvPolynomial σ F)
    (selected tested : Finset σ) (cutoff d : ℕ) (j : SliceAngular tested → ℕ) :
    MvPolynomial (SliceExterior selected) F :=
  ∑ uv ∈ (q.support.filter (onMultiplierSlice selected tested cutoff) ×ˢ
      source.support.filter (onFrozenSourceFace selected tested d)),
    sliceExteriorTerm selected q uv.1 * sliceExteriorTerm selected source uv.2 *
      ∏ i : SliceAngular tested,
        gridPair (sliceMonicGrid grid selected) (Polynomial.X ^ uv.1 i)
          (Polynomial.X ^ (uv.2 i + j i))

omit [DecidableEq F] in
/-- High rectangular coefficients vanish exactly when the corresponding
dual reads vanish. -/
theorem retainedBoxCoefficients_vanishes_iff_dualReads (grid : Finset F)
    (q source : MvPolynomial σ F) (selected tested : Finset σ) (cutoff d : ℕ)
    (room : cutoff+1+d < grid.card) :
    (∀ a : SliceAngular tested → Fin (sliceMonicGrid grid selected).natDegree,
      (∀ i, cutoff+1+d ≤ (a i).val) →
      retainedBoxCoefficients grid q source selected tested cutoff d a = 0) ↔
    ∀ j : SliceAngular tested → ℕ, (∀ i, j i < grid.card-(cutoff+1+d)) →
      retainedBoxDualRead grid q source selected tested cutoff d j = 0 := by
  simpa only [retainedBoxCoefficients, retainedBoxDualRead, sliceMonicGrid_natDegree] using
    (rectangularCoefficientTest_iff_dualReads
      (sliceMonicGrid grid selected) (sliceMonicGrid_monic grid selected)
      (q.support.filter (onMultiplierSlice selected tested cutoff))
      (source.support.filter (onFrozenSourceFace selected tested d))
      (fun u : σ →₀ ℕ => fun i : SliceAngular tested => u i)
      (fun v : σ →₀ ℕ => fun i : SliceAngular tested => v i)
      (sliceExteriorTerm selected q) (sliceExteriorTerm selected source)
      (show cutoff+1+d < (sliceMonicGrid grid selected).natDegree by simpa using room))

/-- Reading an exterior coefficient of the rectangular map gives exactly
the retained coefficient on the original variables. -/
theorem coeff_retainedBoxCoefficients (grid : Finset F) (q source : MvPolynomial σ F)
    (selected tested : Finset σ) (cutoff d : ℕ) (out : σ →₀ ℕ)
    (a : SliceAngular tested → Fin (sliceMonicGrid grid selected).natDegree)
    (align : ∀ i : SliceAngular tested, (a i).val = out i) :
    (retainedBoxCoefficients grid q source selected tested cutoff d a).coeff
        (sliceExteriorExponent selected out) =
      retainedSliceCoefficient grid q source selected tested cutoff d out := by
  unfold retainedBoxCoefficients angularRemainderCoeffs retainedSliceCoefficient
  rw [coeff_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have factors :
      (∏ i : SliceAngular tested,
        (Polynomial.X^(u i+v i) %ₘ sliceMonicGrid grid selected).coeff (a i).val) =
        C (∏ i ∈ tested, (gridPower grid (u i+v i)).coeff (out i)) := by
    simp_rw [sliceMonicGrid_remainder_coeff, align]
    rw [← map_prod]
    exact congrArg C (Finset.prod_coe_sort tested
      (fun i => (gridPower grid (u i+v i)).coeff (out i)))
  have agrees :
      sliceExteriorExponent selected u + sliceExteriorExponent selected v =
        sliceExteriorExponent selected out ↔ ∀ i ∉ selected, out i = u i+v i := by
    constructor
    · intro h i hi
      exact (congrArg (fun e : SliceExterior selected →₀ ℕ => e ⟨i,hi⟩) h).symm
    · intro h
      ext i
      exact (h i i.property).symm
  rw [factors]
  simp only [sliceExteriorTerm, ← monomial_zero', monomial_mul_monomial, add_zero,
    coeff_monomial, agrees]

/-- Complete angular and exterior output indices by fixing every omitted
coordinate at the prescribed frozen exponent. -/
def completeSliceExponent (selected tested : Finset σ) (frozen : ℕ)
    (a : SliceAngular tested → ℕ) (e : SliceExterior selected →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i =>
    if h : i ∈ tested then a ⟨i,h⟩ else if h : i ∉ selected then e ⟨i,h⟩ else frozen)

private theorem completeSliceExponent_angular (selected tested : Finset σ) (frozen : ℕ)
    (a : SliceAngular tested → ℕ) (e : SliceExterior selected →₀ ℕ) (i : SliceAngular tested) :
    completeSliceExponent selected tested frozen a e i = a i := by
  change (if h : (i : σ) ∈ tested then a ⟨i,h⟩
    else if h : (i : σ) ∉ selected then e ⟨i,h⟩ else frozen) = _
  rw [dite_eq_left i.property]

private theorem completeSliceExponent_exterior (selected tested : Finset σ)
    (included : tested ⊆ selected) (frozen : ℕ)
    (a : SliceAngular tested → ℕ) (e : SliceExterior selected →₀ ℕ) :
    sliceExteriorExponent selected (completeSliceExponent selected tested frozen a e) = e := by
  ext i
  have inactive : (i : σ) ∉ tested := fun hi => i.property (included hi)
  change (if h : (i : σ) ∈ tested then a ⟨i,h⟩
    else if h : (i : σ) ∉ selected then e ⟨i,h⟩ else frozen) = _
  rw [dite_eq_right inactive, dite_eq_left i.property]

private theorem completeSliceExponent_frozen (selected tested : Finset σ) (frozen : ℕ)
    (a : SliceAngular tested → ℕ) (e : SliceExterior selected →₀ ℕ)
    (i : σ) (on : i ∈ selected) (off : i ∉ tested) :
    completeSliceExponent selected tested frozen a e i = frozen := by
  change (if h : i ∈ tested then a ⟨i,h⟩
    else if h : i ∉ selected then e ⟨i,h⟩ else frozen) = _
  rw [dite_eq_right off, dite_eq_right (not_not_intro on)]

/-- A zero retained slice on the original variables gives a zero rectangular
remainder throughout the high test box. -/
theorem retainedBoxCoefficients_vanish_of_retainedSlice_vanish
    (grid : Finset F) (q source : MvPolynomial σ F) (selected tested : Finset σ)
    (included : tested ⊆ selected) (cutoff d : ℕ)
    (zero : ∀ out : σ →₀ ℕ,
      (∀ i ∈ tested, cutoff+1+d ≤ out i) →
      (∀ i ∈ selected, i ∉ tested → out i = cutoff+d) →
      retainedSliceCoefficient grid q source selected tested cutoff d out = 0) :
    ∀ a : SliceAngular tested → Fin (sliceMonicGrid grid selected).natDegree,
      (∀ i, cutoff+1+d ≤ (a i).val) →
      retainedBoxCoefficients grid q source selected tested cutoff d a = 0 := by
  intro a high
  ext e
  let out := completeSliceExponent selected tested (cutoff+d) (fun i => (a i).val) e
  have coordinates (i : SliceAngular tested) : (a i).val = out i :=
    (completeSliceExponent_angular selected tested (cutoff+d) (fun i => (a i).val) e i).symm
  rw [← completeSliceExponent_exterior selected tested included (cutoff+d) (fun i => (a i).val) e,
    coeff_retainedBoxCoefficients grid q source selected tested cutoff d out a coordinates]
  simpa using zero out
    (fun i hi => (high ⟨i,hi⟩).trans_eq (coordinates ⟨i,hi⟩))
    (fun i hi notTested =>
      completeSliceExponent_frozen selected tested (cutoff+d) (fun i => (a i).val) e i hi notTested)

/-- The retained coefficients vanish if the high rectangular box vanishes.
Angular output indices beyond the grid range have zero coefficients. -/
theorem retainedSlice_vanish_of_retainedBoxCoefficients_vanish (grid : Finset F)
    (nonempty : grid.Nonempty) (q source : MvPolynomial σ F) (selected tested : Finset σ)
    (cutoff d : ℕ)
    (zero : ∀ a : SliceAngular tested → Fin (sliceMonicGrid grid selected).natDegree,
      (∀ i, cutoff+1+d ≤ (a i).val) →
      retainedBoxCoefficients grid q source selected tested cutoff d a = 0) :
    ∀ out : σ →₀ ℕ,
      (∀ i ∈ tested, cutoff+1+d ≤ out i) →
      retainedSliceCoefficient grid q source selected tested cutoff d out = 0 := by
  intro out high
  by_cases within : ∀ i ∈ tested, out i < grid.card
  · let a : SliceAngular tested → Fin (sliceMonicGrid grid selected).natDegree :=
      fun i => ⟨out i, by rw [sliceMonicGrid_natDegree]; exact within i i.property⟩
    rw [← coeff_retainedBoxCoefficients grid q source selected tested cutoff d out a
      (fun _ => rfl), zero a (fun i => high i i.property)]
    simp
  · push Not at within
    obtain ⟨i, testedI, beyond⟩ := within
    unfold retainedSliceCoefficient
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    split
    · have termZero : (gridPower grid (u i+v i)).coeff (out i) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (((gridPower_natDegree_le grid nonempty _).trans (min_le_right _ _)).trans_lt
            (by have := nonempty.card_pos; omega))
      rw [Finset.prod_eq_zero testedI termZero, mul_zero]
    · rfl

/-- The original retained slice and the dual moment box have identical
vanishing conditions. -/
theorem retainedSlice_vanishes_iff_dualReads (grid : Finset F) (nonempty : grid.Nonempty)
    (q source : MvPolynomial σ F) (selected tested : Finset σ) (included : tested ⊆ selected)
    (cutoff d : ℕ) (room : cutoff+1+d < grid.card) :
    (∀ out : σ →₀ ℕ,
      (∀ i ∈ tested, cutoff+1+d ≤ out i) →
      (∀ i ∈ selected, i ∉ tested → out i = cutoff+d) →
      retainedSliceCoefficient grid q source selected tested cutoff d out = 0) ↔
    ∀ j : SliceAngular tested → ℕ,
      (∀ i, j i < grid.card-(cutoff+1+d)) →
      retainedBoxDualRead grid q source selected tested cutoff d j = 0 := by
  rw [← retainedBoxCoefficients_vanishes_iff_dualReads grid q source selected tested cutoff d room]
  exact ⟨retainedBoxCoefficients_vanish_of_retainedSlice_vanish grid q source selected tested
    included cutoff d, fun zero out high _ =>
      retainedSlice_vanish_of_retainedBoxCoefficients_vanish grid nonempty q source selected tested
        cutoff d zero out high⟩

/-- Extract the coefficient of degree `d` on each frozen axis and retain
the remaining variables as a multivariate polynomial. -/
def frozenLeadingFace (source : MvPolynomial σ F) (frozen : Finset σ) (d : ℕ) :
    MvPolynomial (SliceExterior frozen) F :=
  ∑ v ∈ source.support.filter (onFrozenSourceFace frozen ∅ d), sliceExteriorTerm frozen source v

omit [Fintype σ] in
/-- The support restriction used by the rectangular source is exactly the
restriction that defines the simultaneous frozen leading face. -/
theorem onFrozenSourceFace_eq_sdiff (selected tested : Finset σ) (d : ℕ)
    (v : σ →₀ ℕ) :
    onFrozenSourceFace selected tested d v ↔ onFrozenSourceFace (selected \ tested) ∅ d v := by
  constructor
  · intro h i hi _
    exact h i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  · intro h i hi hn
    exact h i (Finset.mem_sdiff.mpr ⟨hi,hn⟩) (Finset.notMem_empty _)

omit [DecidableEq F] in
/-- No two source terms at the prescribed frozen powers can project to the
same exterior exponent. Thus each coefficient is read directly in the source. -/
theorem coeff_frozenLeadingFace (source : MvPolynomial σ F) (frozen : Finset σ) (d : ℕ)
    (e : SliceExterior frozen →₀ ℕ) :
    (frozenLeadingFace source frozen d).coeff e =
      source.coeff (completeSliceExponent frozen ∅ d (fun _ => 0) e) := by
  let full := completeSliceExponent frozen ∅ d (fun _ => 0) e
  let active := source.support.filter (onFrozenSourceFace frozen ∅ d)
  have atFrozen (i : σ) (hi : i ∈ frozen) : full i = d :=
    completeSliceExponent_frozen frozen ∅ d (fun _ => 0) e i hi (Finset.notMem_empty _)
  have project : sliceExteriorExponent frozen full = e :=
    completeSliceExponent_exterior frozen ∅ (Finset.empty_subset _) d (fun _ => 0) e
  have reconstruct (v : σ →₀ ℕ) (hv : v ∈ active) (same : sliceExteriorExponent frozen v = e) :
      v = full := by
    ext i
    by_cases hi : i ∈ frozen
    · exact ((Finset.mem_filter.mp hv).2 i hi (Finset.notMem_empty _)).trans (atFrozen i hi).symm
    · have h₁ := congrArg (fun x : SliceExterior frozen →₀ ℕ => x ⟨i,hi⟩) same
      have h₂ := congrArg (fun x : SliceExterior frozen →₀ ℕ => x ⟨i,hi⟩) project
      exact h₁.trans h₂.symm
  change (∑ v ∈ active, sliceExteriorTerm frozen source v).coeff e = source.coeff full
  simp only [coeff_sum, sliceExteriorTerm, coeff_monomial]
  by_cases hfull : full ∈ source.support
  · have member : full ∈ active := Finset.mem_filter.mpr ⟨hfull, fun i hi _ => atFrozen i hi⟩
    rw [Finset.sum_eq_single full]
    · simp [project]
    · exact fun v hv different => ite_eq_right (fun same => different (reconstruct v hv same))
    · exact fun absent => (absent member).elim
  · rw [notMem_support_iff.mp hfull]
    apply Finset.sum_eq_zero
    intro v hv
    apply ite_eq_right
    intro same
    apply hfull
    rw [← reconstruct v hv same]
    exact (Finset.mem_filter.mp hv).1

omit [DecidableEq F] in
/-- The contracted source support is the projection of, and has the same
coefficients as, the actual frozen leading face. -/
theorem mem_support_frozenLeadingFace_iff (source : MvPolynomial σ F) (frozen : Finset σ) (d : ℕ)
    (e : SliceExterior frozen →₀ ℕ) :
    e ∈ (frozenLeadingFace source frozen d).support ↔
      completeSliceExponent frozen ∅ d (fun _ => 0) e ∈ source.support := by
  simp only [mem_support_iff, coeff_frozenLeadingFace]

private abbrev frozenCompletion (frozen : Finset σ) (d : ℕ)
    (e : SliceExterior frozen →₀ ℕ) : σ →₀ ℕ :=
  completeSliceExponent frozen ∅ d (fun _ => 0) e

private theorem frozenCompletion_frozen_apply (frozen : Finset σ) (d : ℕ)
    (e : SliceExterior frozen →₀ ℕ) (i : σ) (hi : i ∈ frozen) :
    frozenCompletion frozen d e i = d :=
  completeSliceExponent_frozen frozen ∅ d (fun _ => 0) e i hi (Finset.notMem_empty _)

private theorem frozenCompletion_exterior_apply (frozen : Finset σ) (d : ℕ)
    (e : SliceExterior frozen →₀ ℕ) (i : σ) (hi : i ∉ frozen) :
    frozenCompletion frozen d e i = e ⟨i,hi⟩ :=
  congrArg (fun u : SliceExterior frozen →₀ ℕ => u ⟨i,hi⟩)
    (completeSliceExponent_exterior frozen ∅ (Finset.empty_subset _) d (fun _ => 0) e)

/-- Add frozen axes that were still free after the first extraction. -/
def extendFrozenSet (frozen : Finset σ) (extra : Finset (SliceExterior frozen)) : Finset σ :=
  frozen ∪ extra.image Subtype.val

omit [Fintype σ] in
theorem mem_extendFrozenSet {frozen : Finset σ} {extra : Finset (SliceExterior frozen)}
    {i : σ} : i ∈ extendFrozenSet frozen extra ↔ i ∈ frozen ∨ ∃ j ∈ extra, (j : σ) = i := by
  simp [extendFrozenSet]

/-- Identify the coordinates free after both extractions with those free
after freezing the union at once. -/
def extendFrozenExteriorEquiv (frozen : Finset σ) (extra : Finset (SliceExterior frozen)) :
    SliceExterior extra ≃ SliceExterior (extendFrozenSet frozen extra) where
  toFun i := ⟨i.val.val, by
    intro h
    rcases mem_extendFrozenSet.mp h with already | ⟨j,hj,same⟩
    · exact i.val.property already
    · exact i.property ((Subtype.ext same : j = i.val) ▸ hj)⟩
  invFun i :=
    let j : SliceExterior frozen := ⟨i.val, fun h => i.property (mem_extendFrozenSet.mpr (Or.inl h))⟩
    ⟨j, fun h => i.property (mem_extendFrozenSet.mpr (Or.inr ⟨j,h,rfl⟩))⟩
  left_inv i := Subtype.ext (Subtype.ext rfl)
  right_inv i := Subtype.ext rfl

omit [DecidableEq F] in
/-- Repeated coefficient extraction is the simultaneous frozen face
after the canonical reindexing of its free coordinates. -/
theorem frozenLeadingFace_iterated (source : MvPolynomial σ F)
    (frozen : Finset σ) (extra : Finset (SliceExterior frozen)) (d : ℕ) :
    rename (extendFrozenExteriorEquiv frozen extra)
      (frozenLeadingFace (frozenLeadingFace source frozen d) extra d) =
      frozenLeadingFace source (extendFrozenSet frozen extra) d := by
  let e := extendFrozenExteriorEquiv frozen extra
  ext exponent
  obtain ⟨v,rfl⟩ := Finsupp.mapDomain_surjective e.surjective exponent
  rw [coeff_rename_mapDomain _ e.injective, coeff_frozenLeadingFace,
    coeff_frozenLeadingFace, coeff_frozenLeadingFace]
  change source.coeff (frozenCompletion frozen d (frozenCompletion extra d v)) =
    source.coeff (frozenCompletion (extendFrozenSet frozen extra) d (v.mapDomain e))
  congr 1
  ext i
  by_cases early : i ∈ frozen
  · rw [frozenCompletion_frozen_apply _ _ _ _ early,
      frozenCompletion_frozen_apply _ _ _ _ (mem_extendFrozenSet.mpr (Or.inl early))]
  · let j : SliceExterior frozen := ⟨i,early⟩
    rw [frozenCompletion_exterior_apply _ _ _ _ early]
    change frozenCompletion extra d v j =
      frozenCompletion (extendFrozenSet frozen extra) d (v.mapDomain e) i
    by_cases later : j ∈ extra
    · rw [frozenCompletion_frozen_apply _ _ _ _ later,
        frozenCompletion_frozen_apply _ _ _ _ (mem_extendFrozenSet.mpr (Or.inr ⟨j,later,rfl⟩))]
    · let k : SliceExterior extra := ⟨j,later⟩
      have untouched : i ∉ extendFrozenSet frozen extra := (e k).property
      rw [frozenCompletion_exterior_apply _ _ _ _ later,
        frozenCompletion_exterior_apply _ _ _ _ untouched, Finsupp.mapDomain_equiv_apply]
      change v k = v (e.symm (e k))
      rw [Equiv.symm_apply_apply]

/-- An axis relabeling restricts to an equivalence of the remaining axes. -/
def frozenExteriorCongr {τ : Type*} (frozen : Finset σ) (e : σ ≃ τ) :
    SliceExterior frozen ≃ SliceExterior (frozen.map e.toEmbedding) :=
  Equiv.subtypeEquiv e (fun i => by
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply])

omit [DecidableEq F] in
/-- Taking a frozen coefficient commutes with a relabeling of all axes. -/
theorem frozenLeadingFace_rename_equiv {τ : Type*} [Fintype τ]
    (source : MvPolynomial σ F) (frozen : Finset σ) (e : σ ≃ τ) (d : ℕ) :
    rename (frozenExteriorCongr frozen e) (frozenLeadingFace source frozen d) =
      frozenLeadingFace (rename e source) (frozen.map e.toEmbedding) d := by
  let extEquiv := frozenExteriorCongr frozen e
  ext exponent
  obtain ⟨v,rfl⟩ := Finsupp.mapDomain_surjective extEquiv.surjective exponent
  rw [coeff_rename_mapDomain _ extEquiv.injective, coeff_frozenLeadingFace, coeff_frozenLeadingFace]
  have indices : (frozenCompletion frozen d v).mapDomain e =
      frozenCompletion (frozen.map e.toEmbedding) d (v.mapDomain extEquiv) := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
    by_cases hi : i ∈ frozen
    · have hj : e i ∈ frozen.map e.toEmbedding := Finset.mem_map.mpr ⟨i,hi,rfl⟩
      rw [frozenCompletion_frozen_apply _ _ _ _ hi, frozenCompletion_frozen_apply _ _ _ _ hj]
    · have hj : e i ∉ frozen.map e.toEmbedding := by
        simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using hi
      rw [frozenCompletion_exterior_apply _ _ _ _ hi, frozenCompletion_exterior_apply _ _ _ _ hj,
        Finsupp.mapDomain_equiv_apply]
      change v ⟨i,hi⟩ = v (extEquiv.symm (extEquiv ⟨i,hi⟩))
      rw [Equiv.symm_apply_apply]
  change source.coeff (frozenCompletion frozen d v) =
    (rename e source).coeff (frozenCompletion (frozen.map e.toEmbedding) d (v.mapDomain extEquiv))
  rw [← indices, coeff_rename_mapDomain _ e.injective]

omit [Fintype σ] in
theorem card_extendFrozenSet (frozen : Finset σ) (extra : Finset (SliceExterior frozen)) :
    (extendFrozenSet frozen extra).card = frozen.card + extra.card := by
  have disjoint : Disjoint frozen (extra.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi'
    exact j.property hi
  rw [extendFrozenSet, Finset.card_union_of_disjoint disjoint,
    Finset.card_image_of_injective _ Subtype.val_injective]

/-- Reindex the free axes when their frozen sets are equal. -/
def frozenExteriorOfEq {f g : Finset σ} (same : f = g) :
    SliceExterior f ≃ SliceExterior g :=
  Equiv.subtypeEquivRight (fun i => by rw [same])

omit [DecidableEq F] in
theorem rename_frozenLeadingFace_of_eq (source : MvPolynomial σ F) {f g : Finset σ}
    (same : f = g) (d : ℕ) :
    rename (frozenExteriorOfEq same) (frozenLeadingFace source f d) =
      frozenLeadingFace source g d := by
  subst g
  change rename id (frozenLeadingFace source f d) = _
  rw [rename_id_apply]

/-- With no frozen axes, the coefficient extraction only relabels axes. -/
def frozenExteriorEmptyEquiv (σ : Type*) : σ ≃ SliceExterior (∅ : Finset σ) where
  toFun i := ⟨i, Finset.notMem_empty _⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

omit [DecidableEq F] in
theorem frozenLeadingFace_empty (source : MvPolynomial σ F) (d : ℕ) :
    frozenLeadingFace source ∅ d = rename (frozenExteriorEmptyEquiv σ) source := by
  let e := frozenExteriorEmptyEquiv σ
  ext exponent
  obtain ⟨v,rfl⟩ := Finsupp.mapDomain_surjective e.surjective exponent
  rw [coeff_frozenLeadingFace, coeff_rename_mapDomain _ e.injective]
  congr 1
  ext i
  change frozenCompletion ∅ d (v.mapDomain e) i = v i
  rw [frozenCompletion_exterior_apply _ _ _ _ (Finset.notMem_empty _),
    Finsupp.mapDomain_equiv_apply]
  rfl

end

section SemaevFaces

variable {F : Type*} [Field F]

/-- The same unselected coordinates, indexed by nonmembership in the
singleton face or by inequality with its one axis. -/
def sliceSingletonAxisEquiv {r : ℕ} (axis : Fin r) :
    {i : Fin r // i ≠ axis} ≃ SliceExterior ({axis} : Finset (Fin r)) :=
  Equiv.subtypeEquivRight (fun i => by simp)

/-- The coefficient extraction used by the rectangle agrees with the
single-axis polynomial extraction of the recursive Semaev source. -/
theorem frozenLeadingFace_singleton_eq_split {r : ℕ} (axis : Fin r)
    (source : MvPolynomial (Fin r) F) (d : ℕ) :
    frozenLeadingFace source {axis} d =
      rename (sliceSingletonAxisEquiv axis) ((splitSemaevAxisHom axis source).coeff d) := by
  let e := sliceSingletonAxisEquiv axis
  let isolate := (Equiv.optionSubtypeNe axis).symm
  ext exponent
  obtain ⟨v, rfl⟩ := Finsupp.mapDomain_surjective e.surjective exponent
  rw [coeff_frozenLeadingFace, coeff_rename_mapDomain _ e.injective]
  let full := completeSliceExponent {axis} ∅ d (fun _ => 0) (v.mapDomain e)
  have index : full.mapDomain isolate = v.optionElim d := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    cases i with
    | none =>
      simp only [isolate, Equiv.symm_symm, Equiv.optionSubtypeNe_none, Finsupp.optionElim_apply_none]
      exact completeSliceExponent_frozen {axis} ∅ d (fun _ => 0) (v.mapDomain e)
        axis (Finset.mem_singleton_self _) (Finset.notMem_empty _)
    | some i =>
      simp only [isolate, Equiv.symm_symm, Equiv.optionSubtypeNe_some, Finsupp.optionElim_apply_some]
      have project : sliceExteriorExponent {axis} full = v.mapDomain e :=
        completeSliceExponent_exterior {axis} ∅ (Finset.empty_subset _) d _ _
      have read := congrArg (fun x : SliceExterior ({axis} : Finset (Fin r)) →₀ ℕ => x (e i)) project
      exact read.trans (by rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply])
  change source.coeff full =
    (((optionEquivLeft F _) (rename isolate source)).coeff d).coeff v
  rw [optionEquivLeft_coeff_coeff, ← index, coeff_rename_mapDomain _ isolate.injective]

/-- Freezing one source axis at the full degree gives the square of the
smaller summation polynomial. The power doubles for an input power. -/
theorem frozenLeadingFace_recursiveSemaev_singleton (n m : ℕ)
    (W : WeierstrassCurve F) (t : F) (axis : Fin (n+2)) :
    frozenLeadingFace ((recursiveSemaevAt (n+1) W t)^m) {axis} (m*2^(n+1)) =
      rename ((remainingSemaevAxes axis).trans (sliceSingletonAxisEquiv axis))
        ((recursiveSemaevAt n W t)^(2*m)) := by
  rw [frozenLeadingFace_singleton_eq_split, recursiveSemaevAt_power_axis_top, rename_rename]
  rfl

/-- Freezing axes preserves the coefficient of the monomial of full degree
on the remaining axes. In particular the face defines a nonzero section. -/
theorem frozenLeadingFace_recursiveSemaev_topCoefficient (n : ℕ) (W : WeierstrassCurve F)
    (t : F) (frozen : Finset (Fin (n+1))) :
    (frozenLeadingFace (recursiveSemaevAt n W t) frozen (2^n)).coeff
      (semaevUniformExponent (SliceExterior frozen) (2^n)) = 1 := by
  rw [coeff_frozenLeadingFace]
  have h :
      completeSliceExponent frozen ∅ (2^n) (fun _ => 0)
        (semaevUniformExponent (SliceExterior frozen) (2^n)) =
          semaevUniformExponent (Fin (n+1)) (2^n) := by
    ext i
    by_cases hi : i ∈ frozen
    · rw [frozenCompletion_frozen_apply frozen _ _ i hi, semaevUniformExponent_apply]
    · simp only [frozenCompletion_exterior_apply frozen _ _ i hi, semaevUniformExponent_apply]
  rw [h, recursiveSemaevAt_topCoefficient]

/-- Freezing any set of source variables at full degree gives a relabelled
power of the smaller summation polynomial. The power doubles once for each
removed axis. -/
theorem frozenLeadingFace_recursiveSemaev (n m : ℕ) (W : WeierstrassCurve F) (t : F)
    (frozen : Finset (Fin (n+1))) (fits : frozen.card ≤ n) :
    ∃ e : Fin (n-frozen.card+1) ≃ SliceExterior frozen,
      frozenLeadingFace ((recursiveSemaevAt n W t)^m) frozen (m*2^n) =
        rename e ((recursiveSemaevAt (n-frozen.card) W t)^(2^frozen.card*m)) := by
  induction n generalizing m with
  | zero =>
    have empty : frozen = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero fits)
    subst frozen
    simp only [Finset.card_empty, Nat.sub_zero, Nat.pow_zero, Nat.one_mul]
    exact ⟨frozenExteriorEmptyEquiv _, frozenLeadingFace_empty _ _⟩
  | succ n ih =>
    by_cases empty : frozen = ∅
    · subst frozen
      simp only [Finset.card_empty, Nat.sub_zero, Nat.pow_zero, Nat.one_mul]
      exact ⟨frozenExteriorEmptyEquiv _, frozenLeadingFace_empty _ _⟩
    obtain ⟨axis, member⟩ := Finset.nonempty_of_ne_empty empty
    let idx : Fin (n+1) ≃ SliceExterior ({axis} : Finset (Fin (n+2))) :=
      (remainingSemaevAxes axis).trans (sliceSingletonAxisEquiv axis)
    let tail := Finset.univ.filter (fun j : Fin (n+1) => (idx j).val ∈ frozen)
    let extra := tail.map idx.toEmbedding
    have tailMembership (j : Fin (n+1)) : j ∈ tail ↔ (idx j).val ∈ frozen := by
      simp [tail]
    have shape : extendFrozenSet ({axis} : Finset (Fin (n+2))) extra = frozen := by
      ext i
      rw [mem_extendFrozenSet]
      constructor
      · rintro (included | ⟨label, inExtra, rfl⟩)
        · exact (Finset.mem_singleton.mp included).symm ▸ member
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp inExtra
          exact (tailMembership j).mp hj
      · intro hi
        by_cases same : i = axis
        · exact Or.inl (Finset.mem_singleton.mpr same)
        · let label : SliceExterior ({axis} : Finset (Fin (n+2))) :=
            ⟨i, fun bad => same (Finset.mem_singleton.mp bad)⟩
          obtain ⟨j, hj⟩ := idx.surjective label
          have coordinate : (idx j).val = i := congrArg Subtype.val hj
          exact Or.inr ⟨idx j, Finset.mem_map.mpr
            ⟨j, (tailMembership j).mpr (by rwa [coordinate]), rfl⟩, coordinate⟩
    have card : frozen.card = tail.card+1 := by
      rw [← shape, card_extendFrozenSet, Finset.card_singleton]
      simp only [extra, Finset.card_map, Nat.add_comm 1]
    have tailFits : tail.card ≤ n := by omega
    obtain ⟨smallIndex, smallFace⟩ := ih (2*m) tail tailFits
    let d := m*2^(n+1)
    let source := (recursiveSemaevAt (n+1) W t)^m
    let smaller := (recursiveSemaevAt n W t)^(2*m)
    let join := (extendFrozenExteriorEquiv ({axis} : Finset (Fin (n+2))) extra).trans
      (frozenExteriorOfEq shape)
    have joinFace :
        rename join (frozenLeadingFace (frozenLeadingFace source {axis} d) extra d) =
          frozenLeadingFace source frozen d := by
      change rename (frozenExteriorOfEq shape ∘ extendFrozenExteriorEquiv _ _)
        (frozenLeadingFace (frozenLeadingFace source {axis} d) extra d) = _
      rw [← rename_rename]
      exact (congrArg (rename (frozenExteriorOfEq shape))
        (frozenLeadingFace_iterated source ({axis} : Finset (Fin (n+2))) extra d)).trans
        (rename_frozenLeadingFace_of_eq source shape d)
    have one : frozenLeadingFace source {axis} d = rename idx smaller :=
      frozenLeadingFace_recursiveSemaev_singleton n m W t axis
    have relabel :
        frozenLeadingFace (rename idx smaller) extra d =
          rename (frozenExteriorCongr tail idx) (frozenLeadingFace smaller tail d) :=
      (frozenLeadingFace_rename_equiv smaller tail idx d).symm
    have dSmall : d = (2*m)*2^n := by
      unfold d
      rw [pow_succ]
      ring
    have remaining : n+1-frozen.card = n-tail.card := by omega
    have power : 2^frozen.card*m = 2^tail.card*(2*m) := by
      rw [card, pow_succ]
      ring
    rw [remaining, power]
    refine ⟨(smallIndex.trans (frozenExteriorCongr tail idx)).trans join, ?_⟩
    change frozenLeadingFace source frozen d = _
    rw [← joinFace, one, relabel, dSmall, smallFace]
    simp only [rename_rename]
    rfl

end SemaevFaces

section Paper

variable {F : Type*} [Field F] [DecidableEq F]

/-- A concrete zero-kernel assertion for the dual rectangular map at the
paper's parameters. The source support filter retains its leading face on
the selected untested coordinates. -/
def PaperRectangularInjectivity (W : WeierstrassCurve.Affine F) (n : ℕ) : Prop :=
  ∀ (draw : OrderedSample F (paperGridSize (n+1))) (q : MvPolynomial (Fin (n+1)) F),
    (∀ i, q.degreeOf i < (sampleGrid draw).card) →
    ∀ selected tested : Finset (Fin (n+1)), tested ⊆ selected →
      selected.card = paperMaskCount (n+1)+1 →
      tested.card ≤ paperMaskCount (n+1) → tested.Nonempty →
      (∀ j : SliceAngular tested → ℕ,
        (∀ i, j i < (sampleGrid draw).card -
          (paperMaskCutoff (n+1)+1+paperSourceDegree (n+1))) →
        retainedBoxDualRead (sampleGrid draw) q (recursiveSemaevAt n W draw.1)
          selected tested (paperMaskCutoff (n+1)) (paperSourceDegree (n+1)) j = 0) →
      ¬ (q.support.filter (onMultiplierSlice selected tested (paperMaskCutoff (n+1)))).Nonempty

/-- The paper's output box has positive width. -/
theorem paperRectangularSlice_room (r : ℕ) (large : 4 ≤ r) :
    paperMaskCutoff r+1+paperSourceDegree r < paperGridSize r := by
  let N := paperGridSize r
  let d := paperSourceDegree r
  have gridSize : N = r*d := rfl
  have size : 4*d ≤ N := by
    rw [gridSize]
    exact Nat.mul_le_mul_right _ large
  have dPos : 0 < d := by unfold d paperSourceDegree; positivity
  change N/2-2*d+1+d < N
  omega

/-- The retained rectangle meets the strict positivity inequality for
every allowable number of tested axes. -/
theorem paperRectangularSlice_inequality (r k : ℕ) (large : 4 ≤ r) (positive : 0 < k)
    (testedSize : k ≤ paperMaskCount r) :
    k*(paperMaskCutoff r+paperSourceDegree r) <
      (r-(paperMaskCount r+1)) *
        (paperGridSize r-(paperMaskCutoff r+1+paperSourceDegree r)+1) := by
  let N := paperGridSize r
  let d := paperSourceDegree r
  let C := paperMaskCutoff r
  let K := paperMaskCount r
  have gridSize : N = r*d := rfl
  have size : 4*d ≤ N := by
    rw [gridSize]
    exact Nat.mul_le_mul_right _ large
  have doubled : d = 2 * 2^(r-2) := by
    unfold d paperSourceDegree
    rw [show r-1 = (r-2)+1 by omega, pow_succ']
  have gridEven : N = 2 * (r * 2^(r-2)) := by
    rw [gridSize, doubled]
    ring
  have half : 2*(N/2) = N := by omega
  have clamp : C+2*d = N/2 := by
    change N/2-2*d+2*d = N/2
    omega
  have dPos : 0 < d := by unfold d paperSourceDegree; positivity
  have room : k ≤ r-(K+1) := by
    dsimp only [K, paperMaskCount, paperMaskCount] at *
    omega
  have bound := (coefficientTestBudget half clamp (show C+1 = C+1 by rfl)
    dPos positive room (show N-(C+1)-d = N-(C+1)-d by rfl)).2.2
  change k*(C+d) < (r-(K+1)) * (N-(C+1+d)+1)
  rw [Nat.sub_add_eq N (C+1) d]
  exact bound

/-- In the signed-component convention, the number of remaining axes is
one more than the number of free exterior coordinates of the fibre. -/
theorem paperRectangularSlice_signedComponent_inequality (r k : ℕ) (large : 4 ≤ r)
    (positive : 0 < k) (testedSize : k ≤ paperMaskCount r) :
    let b := paperMaskCutoff r
    let d := paperSourceDegree r
    let a := paperGridSize r - (b + 1 + d) - 1
    let m := r - (paperMaskCount r + 1) - 1
    (k : ℤ) * ((b : ℤ) + d) < ((m : ℤ) + 1) * ((a : ℤ) + 2) := by
  dsimp only
  have width := paperRectangularSlice_room r large
  have exterior : paperMaskCount r + 1 < r := by
    unfold paperMaskCount
    omega
  have a_eq : paperGridSize r - (paperMaskCutoff r + 1 + paperSourceDegree r) - 1 + 2 =
      paperGridSize r - (paperMaskCutoff r + 1 + paperSourceDegree r) + 1 := by omega
  have m_eq : r - (paperMaskCount r + 1) - 1 + 1 =
      r - (paperMaskCount r + 1) := by omega
  have h := paperRectangularSlice_inequality r k large positive testedSize
  rw [← a_eq, ← m_eq] at h
  exact_mod_cast h

/-- Rectangular injectivity supplies the positive-axis slice hypothesis,
with all index changes and the dual pairing accounted for. -/
theorem paperPositiveSliceTest_of_rectangularInjectivity (W : WeierstrassCurve.Affine F)
    (n : ℕ) (large : 4 ≤ n+1) (injective : PaperRectangularInjectivity W n) :
    PaperPositiveSliceTest W n := by
  intro draw q normal selected tested included coreSize testedSize active nonempty
  by_contra! noRetained
  have exactBox := retainedBoxCoefficients_vanish_of_retainedSlice_vanish
    (sampleGrid draw) q (recursiveSemaevAt n W draw.1) selected tested included
    (paperMaskCutoff (n+1)) (paperSourceDegree (n+1)) noRetained
  have room : paperMaskCutoff (n+1)+1+paperSourceDegree (n+1) < (sampleGrid draw).card := by
    rw [sampleGrid_card]
    exact paperRectangularSlice_room _ large
  have dual := (retainedBoxCoefficients_vanishes_iff_dualReads
    (sampleGrid draw) q (recursiveSemaevAt n W draw.1) selected tested _ _ room).mp exactBox
  exact injective draw q normal selected tested included coreSize testedSize active dual nonempty

/-- The dual rectangular zero-kernel assertion is sufficient for the
coefficient-test hypothesis in the main theorem. -/
theorem paperCoefficientTest_of_rectangularInjectivity (W : WeierstrassCurve.Affine F)
    (n : ℕ) (large : 4 ≤ n+1) (injective : PaperRectangularInjectivity W n) :
    PaperCoefficientTest W n :=
  paperCoefficientTest_of_positiveSliceTest W n large
    (paperPositiveSliceTest_of_rectangularInjectivity W n large injective)

end Paper

end SemaevLastFall
