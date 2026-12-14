import SemaevCapped
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Counting for direct Semaev relation collection

This file checks the replay after replacing a summation source by a divisor,
and the finite incidence and search accounting used to obtain a work bound.
The source divisibility, geometric stencil and sampling law are inputs.
-/

namespace SemaevRelationCollection

open Finset

section CappedReplay

open MvPolynomial SemaevLastFall

variable {F V : Type*} [Field F]

/-- A restricted summation source can be paid as one multiple of a
smaller-arity source. All later multiplication gates use the same cap as
before, enlarged only if needed to pay for the two sources. -/
theorem cappedSpace_le_of_source_dvd (common : Set (MvPolynomial V F))
    (small big : MvPolynomial V F) (cap seedCap : ℕ)
    (smallFits : small.totalDegree ≤ seedCap) (bigFits : big.totalDegree ≤ seedCap)
    (factor : small ∣ big) :
    cappedSpace (insert big common) cap ≤
      cappedSpace (insert small common) (max cap seedCap) := by
  apply cappedSpace_le
  · intro f hf fits
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · obtain ⟨multiplier, equality⟩ := factor
      have paid := mem_cappedSpace_of_input (inputs := insert small common)
        (Set.mem_insert _ _) (smallFits.trans (le_max_right cap seedCap))
      have productFits : (multiplier * small).totalDegree ≤ max cap seedCap := by
        rw [mul_comm multiplier small, ← equality]
        exact bigFits.trans (le_max_right cap seedCap)
      rw [equality, mul_comm small multiplier]
      exact mul_mem_cappedSpace paid productFits
    · exact mem_cappedSpace_of_input (Set.mem_insert_of_mem _ hf)
        (fits.trans (le_max_left cap seedCap))
  · intro multiplier _ paid fits
    exact mul_mem_cappedSpace paid (fits.trans (le_max_left cap seedCap))

end CappedReplay

variable {Box Target : Type*} [DecidableEq Target]

/-- Incidences between boxes and targets can be counted in either order. If
each box has at most δ exceptional targets, few targets can be exceptional
on a quarter of the boxes. -/
theorem exceptional_targets_card (boxes : Finset Box) (targets : Finset Target)
    (exceptional : Box → Finset Target) (δ : ℕ)
    (hδ : ∀ box ∈ boxes, (exceptional box ∩ targets).card ≤ δ) :
    ((targets.filter fun t =>
      boxes.card ≤ 4 * (boxes.filter fun box => t ∈ exceptional box).card).card) *
        boxes.card ≤ 4 * boxes.card * δ := by
  let bad := targets.filter fun t =>
    boxes.card ≤ 4 * (boxes.filter fun box => t ∈ exceptional box).card
  have hlower : bad.card * boxes.card ≤
      ∑ t ∈ bad, 4 * (boxes.filter fun box => t ∈ exceptional box).card := by
    calc
      bad.card * boxes.card = ∑ _t ∈ bad, boxes.card := (sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ t ∈ bad, 4 * (boxes.filter fun box => t ∈ exceptional box).card :=
        sum_le_sum fun t ht => (mem_filter.mp ht).2
  have hcount :
      (∑ t ∈ targets, (boxes.filter fun box => t ∈ exceptional box).card) =
        ∑ box ∈ boxes, (exceptional box ∩ targets).card := by
    simp only [card_filter]
    rw [sum_comm]
    congr 1
    ext box
    rw [← card_filter]
    congr 1
    ext t
    simp [and_comm]
  calc
    bad.card * boxes.card ≤
        ∑ t ∈ bad, 4 * (boxes.filter fun box => t ∈ exceptional box).card := hlower
    _ = 4 * ∑ t ∈ bad, (boxes.filter fun box => t ∈ exceptional box).card := by
      rw [mul_sum]
    _ ≤ 4 * ∑ t ∈ targets, (boxes.filter fun box => t ∈ exceptional box).card := by
      exact Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (filter_subset _ _))
    _ = 4 * ∑ box ∈ boxes, (exceptional box ∩ targets).card := by rw [hcount]
    _ ≤ 4 * ∑ _box ∈ boxes, δ := Nat.mul_le_mul_left 4 (sum_le_sum hδ)
    _ = 4 * boxes.card * δ := by
      rw [sum_const_nat fun _ _ => rfl, mul_assoc]

/-- A prefix containing at least half exceptional boxes forces any containing
prefix of at most twice its size to contain at least a quarter. -/
theorem quarter_exceptional_of_double
    {prefixSize extensionSize exceptions extensionExceptions : ℕ}
    (hsize : extensionSize ≤ 2 * prefixSize)
    (hmore : exceptions ≤ extensionExceptions)
    (hhalf : prefixSize ≤ 2 * exceptions) :
    extensionSize ≤ 4 * extensionExceptions := by omega

/-- To get past a prefix of more than twice the visit budget, at least half
its boxes must have been skipped. If every legal skip is exceptional, that
prefix has an exceptional fraction of at least one half. -/
theorem half_exceptional_of_budget
    {prefixSize visits skips exceptions budget : ℕ}
    (hprocessed : prefixSize ≤ visits + skips)
    (hbudget : visits ≤ budget) (hskips : skips ≤ exceptions)
    (hfar : 2 * budget ≤ prefixSize) :
    prefixSize ≤ 2 * exceptions := by omega

/-- When a full collection of assignments is covered by shallow exclusions and
frontier boxes, fewer than half can be covered by the frontier boxes alone
if there are too few visits. -/
theorem half_pruned_of_coverage
    {assignments pruned reached visits boxSize : ℕ}
    (hcovered : assignments ≤ pruned + reached)
    (hbox : reached ≤ visits * boxSize)
    (hbudget : 2 * (visits * boxSize) ≤ assignments) :
    assignments ≤ 2 * pruned := by omega

/-- Quadratic exception counts across several attempts can be bounded by
the square of the sum of their work charges. -/
theorem sum_squared_charges_le (charges : List ℕ) :
    (charges.map fun w => w ^ 2).sum ≤ charges.sum ^ 2 := by
  induction charges with
  | nil => simp
  | cons w tail ih =>
      simp only [List.map_cons, List.sum_cons]
      apply (Nat.add_le_add_left ih _).trans
      rw [add_sq]
      omega

end SemaevRelationCollection
