import Mathlib

namespace SemaevShortRowSupport

open scoped Classical

/-- Once the other positions are fixed, a single class restriction permits
at most `cap` completions of a tuple. -/
theorem restricted_tuple_count {A C : Type*} [Fintype A] {n : ℕ}
    (slot : Fin (n + 1)) (classOf : A → C) (required : (Fin n → A) → C)
    (cap : ℕ) (hfibre : ∀ c, (Finset.univ.filter fun a => classOf a = c).card ≤ cap) :
    (Finset.univ.filter fun t : Fin (n + 1) → A =>
      classOf (t slot) = required (slot.removeNth t)).card ≤ Fintype.card A ^ n * cap := by
  classical
  let completions (t : Fin n → A) : Finset (Fin (n + 1) → A) :=
    (Finset.univ.filter fun a => classOf a = required t).image fun a => slot.insertNth a t
  have hsub :
      (Finset.univ.filter fun t : Fin (n + 1) → A =>
        classOf (t slot) = required (slot.removeNth t)) ⊆ Finset.univ.biUnion completions := by
    intro t ht
    have hlabel := (Finset.mem_filter.mp ht).2
    refine Finset.mem_biUnion.mpr ⟨slot.removeNth t, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr
      ⟨t slot, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlabel⟩,
        Fin.insertNth_self_removeNth slot t⟩
  refine (Finset.card_le_card hsub).trans ?_
  simpa using Finset.card_biUnion_le_card_mul Finset.univ completions cap
    (fun t _ => Finset.card_image_le.trans (hfibre (required t)))

/-- The number of target values attained by tuples violating any one of
a finite collection of single-position restrictions. -/
theorem restricted_target_count {A C G R : Type*} [Fintype A] [Fintype R] {n : ℕ}
    (slot : R → Fin (n + 1)) (classOf : A → C) (required : R → (Fin n → A) → C)
    (target : (Fin (n + 1) → A) → G)
    (cap : ℕ) (hfibre : ∀ c, (Finset.univ.filter fun a => classOf a = c).card ≤ cap) :
    ((Finset.univ.filter fun t : Fin (n + 1) → A =>
      ∃ r, classOf (t (slot r)) = required r ((slot r).removeNth t)).image target).card ≤
      Fintype.card R * (Fintype.card A ^ n * cap) := by
  classical
  let restricted (r : R) : Finset (Fin (n + 1) → A) :=
    Finset.univ.filter fun t =>
      classOf (t (slot r)) = required r ((slot r).removeNth t)
  have hsub : (Finset.univ.filter fun t : Fin (n + 1) → A =>
      ∃ r, classOf (t (slot r)) = required r ((slot r).removeNth t)) ⊆
      Finset.univ.biUnion restricted := by
    intro t ht
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  refine Finset.card_image_le.trans ((Finset.card_le_card hsub).trans ?_)
  simpa using Finset.card_biUnion_le_card_mul Finset.univ restricted
    (Fintype.card A ^ n * cap)
    (fun r _ => restricted_tuple_count (slot r) classOf (required r) cap hfibre)

/-- Rejecting either of two specified classes and all class collisions
removes at most the indicated number of target values. -/
theorem forbidden_or_repeated_target_count {A C G : Type*} [Fintype A] {n : ℕ}
    (classOf : A → C) (zeroClass selectedClass : C)
    (target : (Fin (n + 1) → A) → G)
    (cap : ℕ) (hfibre : ∀ c, (Finset.univ.filter fun a => classOf a = c).card ≤ cap) :
    ((Finset.univ.filter fun t : Fin (n + 1) → A =>
      (∃ i, classOf (t i) = zeroClass ∨ classOf (t i) = selectedClass) ∨
        (∃ i j, i ≠ j ∧ classOf (t i) = classOf (t j))).image target).card ≤
      (2 * (n + 1) + (n + 1) * n) * (Fintype.card A ^ n * cap) := by
  classical
  let Restriction := (Bool × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin n)
  let slot : Restriction → Fin (n + 1) := Sum.elim Prod.snd Prod.fst
  let required : Restriction → (Fin n → A) → C :=
    Sum.elim (fun bi _ => if bi.1 then selectedClass else zeroClass)
      (fun ij rest => classOf (rest ij.2))
  have hsub :
      (Finset.univ.filter fun t : Fin (n + 1) → A =>
        (∃ i, classOf (t i) = zeroClass ∨ classOf (t i) = selectedClass) ∨
          (∃ i j, i ≠ j ∧ classOf (t i) = classOf (t j))) ⊆
      Finset.univ.filter (fun t =>
        ∃ r, classOf (t (slot r)) = required r ((slot r).removeNth t)) := by
    intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp ht).2 with ⟨i, hi | hi⟩ | ⟨i, j, hne, hclass⟩
    · exact ⟨Sum.inl (false, i), by simpa [slot, required] using hi⟩
    · exact ⟨Sum.inl (true, i), by simpa [slot, required] using hi⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne.symm
      exact ⟨Sum.inr (i, k), by simpa [slot, required, Fin.removeNth] using hclass⟩
  refine (Finset.card_le_card (Finset.image_subset_image hsub)).trans ?_
  simpa [Restriction] using restricted_target_count slot classOf required target cap hfibre

end SemaevShortRowSupport
