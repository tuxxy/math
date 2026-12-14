module

public import SemaevRectangularSlice
public import SemaevStacksSignedCoordinateOrder

/-! The retained axes of a paper rectangle in the order of the signed-fibre calculation. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksFibreVanishing

open SemaevLastFall

/-- The exterior dimension in the normalized signed fibre. One exterior
coordinate has been eliminated by the signed equation. -/
def paperSliceFreeExterior (n : ℕ) : ℕ :=
  (n + 1) - (paperMaskCount (n + 1) + 1) - 1

private theorem paperSliceSelection_lt {n : ℕ} (large : 4 ≤ n + 1) :
    paperMaskCount (n + 1) + 1 < n + 1 := by
  unfold paperMaskCount
  omega

/-- Before imposing the signed equation there is one more exterior coordinate. -/
theorem card_paperSliceExterior {n : ℕ} (large : 4 ≤ n + 1)
    (selected : Finset (Fin (n + 1))) (size : selected.card = paperMaskCount (n + 1) + 1) :
    Fintype.card (SliceExterior selected) = paperSliceFreeExterior n + 1 := by
  rw [Fintype.card_subtype_compl (fun i => i ∈ selected), Fintype.card_fin, Fintype.card_coe, size]
  have h := paperSliceSelection_lt large
  unfold paperSliceFreeExterior
  omega

/-- The lower-arity source and the signed-fibre calculation have the same
number of retained coordinate slots. -/
theorem paperSlice_remaining_sourceArity {n : ℕ} (large : 4 ≤ n + 1)
    {selected tested : Finset (Fin (n + 1))} (included : tested ⊆ selected)
    (size : selected.card = paperMaskCount (n + 1) + 1) :
    n - (selected \ tested).card = tested.card + paperSliceFreeExterior n := by
  have h := paperSliceSelection_lt large
  have bound := Finset.card_le_card included
  rw [Finset.card_sdiff_of_subset included, size]
  unfold paperSliceFreeExterior
  omega

/-- Freezing the untested selected axes leaves at least one source coordinate. -/
theorem paperSlice_frozen_fits {n : ℕ} (large : 4 ≤ n + 1)
    {selected tested : Finset (Fin (n + 1))}
    (size : selected.card = paperMaskCount (n + 1) + 1) :
    (selected \ tested).card ≤ n := by
  have h := paperSliceSelection_lt large
  have hs := Finset.card_le_card (Finset.sdiff_subset (s := selected) (t := tested))
  omega

/-- Order the retained coordinates so the coefficient and geometry factors
have the same tested and exterior slots. -/
def paperSignedRetainedOrder {n : ℕ} (large : 4 ≤ n + 1)
    {selected tested : Finset (Fin (n + 1))}
    (size : selected.card = paperMaskCount (n + 1) + 1) :
    SliceAngular tested ⊕ SliceExterior selected ≃ Fin (tested.card + paperSliceFreeExterior n + 1) :=
  mixedSignedOrder (Fintype.equivFinOfCardEq (Fintype.card_coe tested))
    (Fintype.equivFinOfCardEq (card_paperSliceExterior large selected size))


/-- The chosen scheme order labels exactly the variables of the leading face. -/
def paperSignedRetainedAxes {n : ℕ} (large : 4 ≤ n + 1)
    {selected tested : Finset (Fin (n + 1))} (included : tested ⊆ selected)
    (size : selected.card = paperMaskCount (n + 1) + 1) :
    Fin (tested.card + paperSliceFreeExterior n + 1) ≃
      SliceExterior (@sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) selected tested) :=
  (paperSignedRetainedOrder large (tested := tested) size).symm.trans (retainedAxisEquiv included)

/-- Recombining the two coefficient families recovers the chosen scheme order. -/
theorem paperSignedRetainedAxes_comp {n : ℕ} (large : 4 ≤ n + 1)
    {selected tested : Finset (Fin (n + 1))} (included : tested ⊆ selected)
    (size : selected.card = paperMaskCount (n + 1) + 1) :
    (retainedAxisEquiv included).trans (paperSignedRetainedAxes large included size).symm =
      paperSignedRetainedOrder large (tested := tested) size := by
  apply Equiv.ext
  intro i
  simp [paperSignedRetainedAxes]

/-- Exterior weights may be assigned to the distinguished exterior coordinate. -/
theorem paperSliceExterior_nonempty {n : ℕ} (large : 4 ≤ n+1)
    (selected : Finset (Fin (n+1))) (size : selected.card = paperMaskCount (n+1)+1) :
    Nonempty (SliceExterior selected) :=
  ⟨(Fintype.equivFinOfCardEq (card_paperSliceExterior large selected size)).symm 0⟩

end SemaevGeometry.StacksFibreVanishing

#print axioms SemaevGeometry.StacksFibreVanishing.paperSlice_remaining_sourceArity
#print axioms SemaevGeometry.StacksFibreVanishing.paperSignedRetainedOrder
#print axioms SemaevGeometry.StacksFibreVanishing.paperSignedRetainedAxes_comp
