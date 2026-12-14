module

public import SemaevSamplingProjection
public import SemaevFrobenius
import Mathlib.Tactic

/-!
# The signed-lift count

The two groups below are the fixed and anti-fixed subgroups of Frobenius.
The collision-aware count uses their size bounds and a cancellation pivot
with magnitude one. The torsion-based count also covers smaller arity.
-/

@[expose] public section

namespace SemaevLastFall

open scoped BigOperators
open Function

universe u

section Counts

variable {F G : Type u} [AddCommGroup G]
variable (rational anti : AddSubgroup G)

/-- A fibre inside a subgroup injects into the multiplication kernel on
the ambient group. Finiteness of that kernel is required when using `Nat.card`. -/
theorem subgroupMultiplicationFibreBound (H : AddSubgroup G) (n : ℕ) (T : G)
    [Finite {P : G // n • P = 0}] :
    Nat.card {P : H // n • (P : G) = T} ≤ Nat.card {P : G // n • P = 0} := by
  classical
  by_cases h : Nonempty {P : H // n • (P : G) = T}
  · obtain ⟨a⟩ := h
    let f (x : {P : H // n • (P : G) = T}) : {P : G // n • P = 0} :=
      ⟨(x.val : G) - a.val, by rw [nsmul_sub, x.property, a.property, sub_self]⟩
    apply Nat.card_le_card_of_injective f
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact sub_left_inj.mp (congrArg Subtype.val hxy)
  · have : IsEmpty {P : H // n • (P : G) = T} := not_nonempty_iff.mp h
    rw [Nat.card_eq_zero.mpr (Or.inl this)]
    exact Nat.zero_le _

/-- Select one of the two groups a lifted point may belong to. -/
def liftGroup : Bool → AddSubgroup G
  | false => rational
  | true => anti

noncomputable instance [Fintype rational] [Fintype anti] (tag : Bool) :
    Fintype (liftGroup rational anti tag) := by cases tag <;> assumption

variable (F) in
/-- An active label is described by its lift. A label of zero signed
multiplicity is described directly by its abscissa. -/
def LiftSlot (m : ℕ) (tag : Bool) : Type u :=
  if m = 0 then F else liftGroup rational anti tag

noncomputable instance [Fintype F] [Fintype rational] [Fintype anti] (m : ℕ) (tag : Bool) :
    Fintype (LiftSlot F rational anti m tag) := by
  unfold LiftSlot
  split
  · infer_instance
  · cases tag <;> assumption

private def zeroSlotEquiv (m : ℕ) (tag : Bool) (h : m = 0) :
    LiftSlot F rational anti m tag ≃ F := Equiv.cast (ite_eq_left h)

private def activeSlotEquiv (m : ℕ) (tag : Bool) (h : m ≠ 0) :
    LiftSlot F rational anti m tag ≃ (liftGroup rational anti tag) := Equiv.cast (ite_eq_right h)

private def makeSlot (m : ℕ) (tag : Bool) (label : F) (P : G)
    (placed : m ≠ 0 → P ∈ liftGroup rational anti tag) :
    LiftSlot F rational anti m tag :=
  if h : m = 0 then (zeroSlotEquiv (F := F) rational anti m tag h).symm label
  else (activeSlotEquiv (F := F) rational anti m tag h).symm ⟨P, placed h⟩

private def slotPoint {m : ℕ} {tag : Bool} (z : LiftSlot F rational anti m tag) : G :=
  if h : m = 0 then 0 else (activeSlotEquiv rational anti m tag h z).val

private def slotLabel [Inhabited F] (abscissa : G → Option F)
    {m : ℕ} {tag : Bool} (z : LiftSlot F rational anti m tag) : F :=
  if h : m = 0 then zeroSlotEquiv rational anti m tag h z
  else (abscissa (slotPoint rational anti z)).getD default

private theorem slotPoint_mem {m : ℕ} {tag : Bool} (z : LiftSlot F rational anti m tag) :
    slotPoint rational anti z ∈ liftGroup rational anti tag := by
  unfold slotPoint
  split
  · exact AddSubgroup.zero_mem _
  · exact Subtype.property _

private theorem slotPoint_makeSlot_mult (m : ℕ) (tag : Bool) (label : F) (P : G)
    (placed : m ≠ 0 → P ∈ liftGroup rational anti tag) :
    m • slotPoint rational anti (makeSlot rational anti m tag label P placed) = m • P := by
  by_cases h : m = 0
  · simp [h]
  · simp [slotPoint, makeSlot, h]

private theorem slotLabel_makeSlot [Inhabited F] (abscissa : G → Option F)
    (m : ℕ) (tag : Bool) (label : F) (P : G)
    (placed : m ≠ 0 → P ∈ liftGroup rational anti tag)
    (coord : m ≠ 0 → abscissa P = some label) :
    slotLabel rational anti abscissa (makeSlot rational anti m tag label P placed) = label := by
  by_cases h : m = 0
  · simp [slotLabel, makeSlot, h]
  · simp [slotLabel, slotPoint, makeSlot, h, coord h]

private theorem slotSize [Fintype F] [Fintype rational] [Fintype anti] (L : ℕ)
    (hF : Fintype.card F ≤ L) (hA : Fintype.card rational ≤ L)
    (hB : Fintype.card anti ≤ L) (m : ℕ) (tag : Bool) :
    Fintype.card (LiftSlot F rational anti m tag) ≤ L := by
  by_cases hm : m = 0
  · let e : LiftSlot F rational anti m tag ≃ F := Equiv.cast (ite_eq_left hm)
    exact (Fintype.card_congr e).trans_le hF
  · let e : LiftSlot F rational anti m tag ≃ liftGroup rational anti tag :=
      Equiv.cast (ite_eq_right hm)
    apply (Fintype.card_congr e).trans_le
    cases tag <;> assumption

/-- The point event for one magnitude vector. Coordinates with magnitude
zero impose no constraint on the choice of lift. -/
def weightedLiftEvent {j : ℕ} (abscissa : G → Option F)
    (m : Fin j → ℕ) (sample : OrderedSample F j) : Prop :=
  ∃ P : Fin j → G,
    (∀ i, m i ≠ 0 → (P i ∈ rational ∨ P i ∈ anti) ∧ abscissa (P i) = some (sample.2 i)) ∧
      let T := ∑ i, m i • P i
      (T ∈ rational ∨ T ∈ anti) ∧ abscissa T = some sample.1

private abbrev Choices {j : ℕ} (m : Fin j → ℕ) (tags : Fin j → Bool) :=
  ∀ i, LiftSlot F rational anti (m i) (tags i)

private def weightedSum {j : ℕ} {m : Fin j → ℕ} {tags : Fin j → Bool}
    (z : Choices rational anti (F := F) m tags) : G :=
  ∑ i, m i • slotPoint rational anti (z i)

private def oppositeSum {j : ℕ} {m : Fin j → ℕ} {tags : Fin j → Bool}
    (target : Bool) (z : Choices rational anti (F := F) m tags) : G :=
  ∑ i, if tags i = target then 0 else m i • slotPoint rational anti (z i)

private abbrev ActiveOpposite {j : ℕ} (m : Fin j → ℕ) (tags : Fin j → Bool) (target : Bool) :=
  ∃ i, m i ≠ 0 ∧ tags i ≠ target

private theorem oppositeSum_eq_zero {j : ℕ} {m : Fin j → ℕ} {tags : Fin j → Bool}
    (disjoint : Disjoint rational anti) (target : Bool)
    (z : Choices rational anti (F := F) m tags)
    (ht : weightedSum rational anti z ∈ liftGroup rational anti target) :
    oppositeSum rational anti target z = 0 := by
  let same : G := ∑ i, if tags i = target then m i • slotPoint rational anti (z i) else 0
  have hs : same ∈ liftGroup rational anti target := by
    apply AddSubgroup.sum_mem
    intro i _
    split_ifs with hi
    · rw [← hi]
      exact AddSubgroup.nsmul_mem _ (slotPoint_mem rational anti (z i)) _
    · exact AddSubgroup.zero_mem _
  have hop : oppositeSum rational anti target z ∈ liftGroup rational anti (!target) := by
    apply AddSubgroup.sum_mem
    intro i _
    split_ifs with hi
    · exact AddSubgroup.zero_mem _
    · have hi' : tags i = !target := by cases target <;> cases h : tags i <;> simp_all
      rw [← hi']
      exact AddSubgroup.nsmul_mem _ (slotPoint_mem rational anti (z i)) _
  have hsum : same + oppositeSum rational anti target z = weightedSum rational anti z := by
    unfold oppositeSum weightedSum
    dsimp only [same]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hgroups : Disjoint (liftGroup rational anti target) (liftGroup rational anti (!target)) := by
    cases target
    · exact disjoint
    · exact disjoint.symm
  exact oppositeSummandZero _ _ hgroups same _ hs hop (hsum ▸ ht)

private lemma sum_pivot {M : Type*} [AddCommMonoid M] {j : ℕ} (f : Fin j → M) (i : Fin j) :
    (∑ k, f k) = f i + ∑ k : {k : Fin j // k ≠ i}, f k.val := by
  classical
  have he : (Finset.univ : Finset {k : Fin j // k ≠ i}) =
      (Finset.univ : Finset (Fin j)).subtype (fun k => k ≠ i) := by
    ext k
    simp
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), he,
    Finset.sum_subtype_eq_sum_filter]
  rw [show (Finset.univ : Finset (Fin j)).erase i = Finset.univ.filter (fun k => k ≠ i) by
    ext k
    simp]

private def describe {j : ℕ} [Inhabited F] (abscissa : G → Option F)
    {m : Fin j → ℕ} {tags : Fin j → Bool}
    (z : Choices rational anti (F := F) m tags) : F × (Fin j → F) :=
  ((abscissa (weightedSum rational anti z)).getD default, fun i => slotLabel rational anti abscissa (z i))

private theorem describe_makeSlot {j : ℕ} [Inhabited F] (abscissa : G → Option F)
    (m : Fin j → ℕ) (tags : Fin j → Bool) (x : OrderedSample F j) (P : Fin j → G)
    (placed : ∀ i, m i ≠ 0 → P i ∈ liftGroup rational anti (tags i))
    (coord : ∀ i, m i ≠ 0 → abscissa (P i) = some (x.2 i))
    (target : abscissa (∑ i, m i • P i) = some x.1) :
    describe rational anti abscissa
      (fun i => makeSlot rational anti (m i) (tags i) (x.2 i) (P i) (placed i)) =
      (x.1, (x.2 : Fin j → F)) := by
  apply Prod.ext
  · unfold describe weightedSum
    simp only [slotPoint_makeSlot_mult, target, Option.getD_some]
  · funext i
    exact slotLabel_makeSlot rational anti abscissa (m i) (tags i) (x.2 i) (P i)
      (placed i) (coord i)

private theorem mixedFibreBoundEligible {j M L : ℕ} [Fintype F] [Fintype rational] [Fintype anti]
    (hF : Fintype.card F ≤ L) (hA : Fintype.card rational ≤ L) (hB : Fintype.card anti ≤ L)
    (m : Fin j → ℕ) (eligible : Fin j → Prop)
    (torsion : ∀ (b : Bool) (i : Fin j), eligible i → ∀ Q : G,
      Nat.card {P : liftGroup rational anti b // m i • (P : G) = Q} ≤ M)
    (tags : Fin j → Bool) (target : Bool) :
    Nat.card {z : Choices rational anti (F := F) m tags //
      oppositeSum rational anti target z = 0 ∧ (∃ i, eligible i ∧ m i ≠ 0 ∧ tags i ≠ target)} ≤ M * L ^ (j - 1) := by
  classical
  by_cases active : (∃ i, eligible i ∧ m i ≠ 0 ∧ tags i ≠ target)
  · obtain ⟨pivot, heligible, hmult, htag⟩ := active
    let D : Fin j → Type u := fun i => LiftSlot F rational anti (m i) (tags i)
    let rhs (rest : ∀ k : {k : Fin j // k ≠ pivot}, D k.val) : G :=
      -(∑ k : {k : Fin j // k ≠ pivot}, if tags k.val = target then 0
        else m k.val • slotPoint rational anti (rest k))
    let eqn (rest : ∀ k : {k : Fin j // k ≠ pivot}, D k.val) (value : D pivot) : Prop :=
      m pivot • slotPoint rational anti value = rhs rest
    have heqn (z : ∀ i, D i) (hz : oppositeSum rational anti target z = 0) :
        eqn (fun k => z k.val) (z pivot) := by
      unfold oppositeSum at hz
      rw [sum_pivot _ pivot, ite_eq_right htag] at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hpart (rest : ∀ k : {k : Fin j // k ≠ pivot}, D k.val) :
        Nat.card {value : D pivot // eqn rest value} ≤ M := by
      let slotEquiv : D pivot ≃ liftGroup rational anti (tags pivot) :=
        activeSlotEquiv rational anti (m pivot) (tags pivot) hmult
      let encode : {value : D pivot // eqn rest value} →
          {P : liftGroup rational anti (tags pivot) // m pivot • (P : G) = rhs rest} :=
        fun z => ⟨slotEquiv z.val, by
          have h := z.property
          simpa [eqn, slotPoint, hmult, slotEquiv] using h⟩
      have injective : Injective encode := by
        intro x y eq
        apply Subtype.ext
        have h := congrArg (fun p : {P : liftGroup rational anti (tags pivot) //
          m pivot • (P : G) = rhs rest} => p.val) eq
        exact slotEquiv.injective h
      exact (Nat.card_le_card_of_injective encode injective).trans
        (torsion _ _ heligible _)
    let mapCount : {z : Choices rational anti (F := F) m tags //
        oppositeSum rational anti target z = 0 ∧ (∃ i, eligible i ∧ m i ≠ 0 ∧ tags i ≠ target)} →
        {z : ∀ i, D i // eqn (fun k => z k.val) (z pivot)} :=
      fun z => ⟨z.val, heqn z.val z.property.1⟩
    exact (Nat.card_le_card_of_injective mapCount
      (fun x y h => Subtype.ext (congrArg (fun z : {z : ∀ i, D i //
        eqn (fun k => z k.val) (z pivot)} => z.val) h))).trans
      (oneCoordinateConstraintCount pivot D eqn L (M)
        (fun i => slotSize rational anti L hF hA hB (m i) (tags i)) hpart)
  · have hemp : IsEmpty {z : Choices rational anti (F := F) m tags //
        oppositeSum rational anti target z = 0 ∧ (∃ i, eligible i ∧ m i ≠ 0 ∧ tags i ≠ target)} :=
      ⟨fun z => active z.property.2⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
    exact Nat.zero_le _

private theorem mixedFibreBound {j r L : ℕ} [Fintype F] [Fintype rational] [Fintype anti]
    (hF : Fintype.card F ≤ L) (hA : Fintype.card rational ≤ L) (hB : Fintype.card anti ≤ L)
    (m : Fin j → ℕ) (hmax : ∀ i, m i ≤ r)
    (torsion : ∀ (b : Bool) (n : ℕ), n ≠ 0 → n ≤ r → ∀ Q : G,
      Nat.card {P : liftGroup rational anti b // n • (P : G) = Q} ≤ r ^ 2)
    (tags : Fin j → Bool) (target : Bool) :
    Nat.card {z : Choices rational anti (F := F) m tags //
      oppositeSum rational anti target z = 0 ∧ ActiveOpposite m tags target} ≤ r ^ 2 * L ^ (j - 1) := by
  have he : (∃ i, m i ≠ 0 ∧ m i ≠ 0 ∧ tags i ≠ target) ↔ ActiveOpposite m tags target := by
    simp only [← and_assoc, and_self]
  simpa only [he] using mixedFibreBoundEligible rational anti hF hA hB m (fun i => m i ≠ 0)
    (fun b i hi Q => torsion b (m i) hi (hmax i) Q) tags target

/-- The raw geometric count follows from sizes of the two Frobenius
subgroups and a bound on the multiplication fibres of each subgroup. -/
theorem weightedLiftEvent_rawCount {j r L : ℕ}
    [Fintype F] [Inhabited F] [Fintype rational] [Fintype anti]
    (disjoint : Disjoint rational anti)
    (hF : Fintype.card F ≤ L) (hA : Fintype.card rational ≤ L) (hB : Fintype.card anti ≤ L)
    (m : Fin j → ℕ) (hmax : ∀ i, m i ≤ r)
    (torsion : ∀ (b : Bool) (n : ℕ), n ≠ 0 → n ≤ r → ∀ Q : G,
      Nat.card {P : liftGroup rational anti b // n • (P : G) = Q} ≤ r ^ 2)
    (abscissa : G → Option F) :
    Nat.card {x : OrderedSample F j // weightedLiftEvent rational anti abscissa m x} ≤
      2 * L ^ j + 2 ^ (j + 1) * r ^ 2 * L ^ (j - 1) := by
  classical
  let Cases : Sum Bool ((Fin j → Bool) × Bool) → Type u
    | .inl b => Choices rational anti (F := F) m (fun _ => b)
    | .inr (tags, target) =>
      {z : Choices rational anti (F := F) m tags //
        oppositeSum rational anti target z = 0 ∧ ActiveOpposite m tags target}
  have hFin (i) : Fintype (Cases i) := by
    cases i with
    | inl b =>
        change Fintype (Choices rational anti (F := F) m (fun _ => b))
        infer_instance
    | inr pair =>
        rcases pair with ⟨tags, target⟩
        dsimp [Cases]
        infer_instance
  let encode : ∀ i, Cases i → F × (Fin j → F)
    | .inl _, z => describe rational anti abscissa z
    | .inr (_, _), z => describe rational anti abscissa z.val
  refine @signedLiftRawCount F j r L (weightedLiftEvent rational anti abscissa m)
    Cases hFin encode ?_ ?_ ?_
  · intro x hx
    obtain ⟨P, hP, hgroup, htarget⟩ := hx
    have htype (i : Fin j) (hi : m i ≠ 0) : ∃ b, P i ∈ liftGroup rational anti b := by
      rcases (hP i hi).1 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    let tags (i : Fin j) : Bool := if hi : m i ≠ 0 then (htype i hi).choose else false
    have placed (i : Fin j) (hi : m i ≠ 0) : P i ∈ liftGroup rational anti (tags i) := by
      simpa [tags, hi] using (htype i hi).choose_spec
    have htypeTarget : ∃ b, (∑ i, m i • P i) ∈ liftGroup rational anti b := by
      rcases hgroup with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨target, ht⟩ := htypeTarget
    by_cases hactive : ActiveOpposite m tags target
    · let z : Choices rational anti (F := F) m tags :=
        fun i => makeSlot rational anti (m i) (tags i) (x.2 i) (P i) (placed i)
      have hz : weightedSum rational anti z = ∑ i, m i • P i := by
        unfold weightedSum
        simp only [z, slotPoint_makeSlot_mult]
      have hzop := oppositeSum_eq_zero rational anti disjoint target z (hz.symm ▸ ht)
      exact ⟨.inr (tags, target), ⟨z, hzop, hactive⟩,
        describe_makeSlot rational anti abscissa m tags x P placed (fun i hi => (hP i hi).2) htarget⟩
    · have hplaced (i : Fin j) (hi : m i ≠ 0) : P i ∈ liftGroup rational anti target := by
        have he : tags i = target := by
          by_contra ne
          exact hactive ⟨i, hi, ne⟩
        exact he ▸ placed i hi
      let z : Choices rational anti (F := F) m (fun _ => target) :=
        fun i => makeSlot rational anti (m i) target (x.2 i) (P i) (hplaced i)
      exact ⟨.inl target, z, describe_makeSlot rational anti abscissa m (fun _ => target)
        x P hplaced (fun i hi => (hP i hi).2) htarget⟩
  · intro b
    have hcount : Nat.card (Choices rational anti (F := F) m (fun _ => b)) ≤ L ^ j := by
      change Nat.card (∀ i, LiftSlot F rational anti (m i) b) ≤ L ^ j
      rw [Nat.card_pi]
      calc
        _ ≤ ∏ _i : Fin j, L := Finset.prod_le_prod fun i _ => by
          rw [Nat.card_eq_fintype_card]
          exact slotSize rational anti L hF hA hB (m i) b
        _ = _ := by simp
    exact le_of_eq_of_le (@Nat.card_eq_fintype_card (Cases (.inl b)) (hFin (.inl b))).symm hcount
  · rintro ⟨tags, target⟩
    have hcount := mixedFibreBound rational anti hF hA hB m hmax torsion tags target
    exact le_of_eq_of_le
      (@Nat.card_eq_fintype_card (Cases (.inr (tags, target))) (hFin (.inr (tags, target)))).symm hcount

/-- If an opposite-type label has magnitude one, cancellation pins its
lift uniquely. Otherwise only labels of magnitude at least two need two
possible group labels. This gives a count without a torsion bound. -/
theorem weightedLiftEvent_rawCount_noTorsion {j d L : ℕ}
    [Fintype F] [Inhabited F] [Fintype rational] [Fintype anti]
    (disjoint : Disjoint rational anti)
    (hF : Fintype.card F ≤ L) (hA : Fintype.card rational ≤ L) (hB : Fintype.card anti ≤ L)
    (m : Fin j → ℕ) (hd : (Finset.univ.filter fun i => 1 < m i).card ≤ d)
    (abscissa : G → Option F) :
    Nat.card {x : OrderedSample F j // weightedLiftEvent rational anti abscissa m x} ≤
      2 ^ (d + 1) * L ^ j + 2 ^ (j + 1) * L ^ (j - 1) := by
  classical
  let high := (Finset.univ : Finset (Fin j)).filter (fun i => 1 < m i)
  let lowCase := (↥high → Bool) × Bool
  let highCase := (Fin j → Bool) × Bool
  let extend (s : lowCase) (i : Fin j) := if hi : i ∈ high then s.1 ⟨i, hi⟩ else s.2
  let Cases : Sum lowCase highCase → Type u
    | .inl s => Choices rational anti (F := F) m (extend s)
    | .inr (tags, target) =>
      {z : Choices rational anti (F := F) m tags // oppositeSum rational anti target z = 0 ∧
        ∃ i, m i = 1 ∧ m i ≠ 0 ∧ tags i ≠ target}
  have hFin (i) : Fintype (Cases i) := by
    cases i with
    | inl s => dsimp [Cases]; infer_instance
    | inr s => rcases s with ⟨tags, target⟩; dsimp [Cases]; infer_instance
  let encode : ∀ i, Cases i → F × (Fin j → F)
    | .inl _, z => describe rational anti abscissa z
    | .inr (_, _), z => describe rational anti abscissa z.val
  let observe : OrderedSample F j ↪ F × (Fin j → F) :=
    ⟨fun x => (x.1, x.2), fun x y h => Prod.ext
      (congrArg (fun z : F × (Fin j → F) => z.1) h)
      (Function.Embedding.ext (congrFun (congrArg (fun z : F × (Fin j → F) => z.2) h)))⟩
  have hcover (x : OrderedSample F j) (hx : weightedLiftEvent rational anti abscissa m x) :
      ∃ i w, encode i w = observe x := by
    obtain ⟨P, hP, hgroup, htarget⟩ := hx
    have htype (i : Fin j) (hi : m i ≠ 0) : ∃ b, P i ∈ liftGroup rational anti b := by
      rcases (hP i hi).1 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    let tags (i : Fin j) : Bool := if hi : m i ≠ 0 then (htype i hi).choose else false
    have placed (i : Fin j) (hi : m i ≠ 0) : P i ∈ liftGroup rational anti (tags i) := by
      simpa [tags, hi] using (htype i hi).choose_spec
    have ht' : ∃ b, (∑ i, m i • P i) ∈ liftGroup rational anti b := by
      rcases hgroup with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨target, ht⟩ := ht'
    by_cases hsingle : ∃ i, m i = 1 ∧ m i ≠ 0 ∧ tags i ≠ target
    · let z : Choices rational anti (F := F) m tags :=
        fun i => makeSlot rational anti (m i) (tags i) (x.2 i) (P i) (placed i)
      have hz : weightedSum rational anti z = ∑ i, m i • P i := by
        unfold weightedSum
        simp only [z, slotPoint_makeSlot_mult]
      have hzop := oppositeSum_eq_zero rational anti disjoint target z (hz.symm ▸ ht)
      exact ⟨.inr (tags, target), ⟨z, hzop, hsingle⟩,
        describe_makeSlot rational anti abscissa m tags x P placed (fun i hi => (hP i hi).2) htarget⟩
    · let s : lowCase := ⟨fun i => tags i.val, target⟩
      have hplaced (i : Fin j) (hi : m i ≠ 0) : P i ∈ liftGroup rational anti (extend s i) := by
        by_cases hh : i ∈ high
        · simpa [extend, s, hh] using placed i hi
        · have hm : m i = 1 := by
            simp only [high, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hh
            omega
          have he : tags i = target := by
            by_contra ne
            exact hsingle ⟨i, hm, hi, ne⟩
          simpa [extend, s, hh, he] using placed i hi
      let z : Choices rational anti (F := F) m (extend s) :=
        fun i => makeSlot rational anti (m i) (extend s i) (x.2 i) (P i) (hplaced i)
      exact ⟨.inl s, z, describe_makeSlot rational anti abscissa m (extend s)
        x P hplaced (fun i hi => (hP i hi).2) htarget⟩
  let : ∀ i, Fintype (Cases i) := hFin
  apply (@countLiftCover _ _ _ _ _ observe Cases hFin encode hcover).trans
  rw [Fintype.sum_sum_type]
  have hpure (s : lowCase) : @Fintype.card (Cases (.inl s)) (hFin (.inl s)) ≤ L ^ j := by
    have hc : Nat.card (Choices rational anti (F := F) m (extend s)) ≤ L ^ j := by
      change Nat.card (∀ i, LiftSlot F rational anti (m i) (extend s i)) ≤ L ^ j
      rw [Nat.card_pi]
      calc
        _ ≤ ∏ _i : Fin j, L := Finset.prod_le_prod fun i _ => by
          rw [Nat.card_eq_fintype_card]
          exact slotSize rational anti L hF hA hB (m i) (extend s i)
        _ = _ := by simp
    exact le_of_eq_of_le (@Nat.card_eq_fintype_card _ (hFin (.inl s))).symm hc
  have hfibre (b : Bool) (i : Fin j) (hi : m i = 1) (Q : G) :
      Nat.card {P : liftGroup rational anti b // m i • (P : G) = Q} ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_le_one_iff_subsingleton.mpr
    constructor
    intro x y
    have hx := x.property
    have hy := y.property
    simp only [hi, one_nsmul] at hx hy
    exact Subtype.ext (Subtype.ext (hx.trans hy.symm))
  have hmixed (s : highCase) : @Fintype.card (Cases (.inr s)) (hFin (.inr s)) ≤ L ^ (j - 1) := by
    obtain ⟨tags, target⟩ := s
    have hc := mixedFibreBoundEligible rational anti hF hA hB m (fun i => m i = 1)
      hfibre tags target
    exact le_of_eq_of_le (@Nat.card_eq_fintype_card _ (hFin (.inr (tags, target)))).symm
      (by simpa only [one_mul] using hc)
  calc
    _ ≤ (∑ _ : lowCase, L ^ j) + ∑ _ : highCase, L ^ (j - 1) :=
      Nat.add_le_add (Finset.sum_le_sum fun s _ => hpure s) (Finset.sum_le_sum fun s _ => hmixed s)
    _ = 2 ^ (high.card + 1) * L ^ j + 2 ^ (j + 1) * L ^ (j - 1) := by
      simp [lowCase, highCase, pow_succ, Nat.mul_assoc]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide) (Nat.succ_le_succ hd))) _

end Counts


section Projection

variable {F G : Type u} [AddCommGroup G]
variable (rational anti : AddSubgroup G)
variable (abscissa : G → Option F)
variable (allLifts : ∀ x : F, ∃ P : G, abscissa P = some x)
variable (negLifts : ∀ P : G, abscissa (-P) = abscissa P)
variable (pairLifts : ∀ (P Q : G) (x : F), abscissa P = some x → abscissa Q = some x →
  P = Q ∨ P = -Q)
variable (types : ∀ (P : G) (x : F), abscissa P = some x → P ∈ rational ∨ P ∈ anti)

include allLifts negLifts pairLifts types in
/-- On each profile the ungrouped lifted-point event is exactly the
union of the events for its signed magnitude vectors. -/
theorem liftedProfile_iff_weightedLiftEvents {N r : ℕ} (p : CountedGridProfile N r)
    (draw : OrderedSample F (r - p.1.val)) :
    (∃ P : Fin r → G,
      (∀ i, abscissa (P i) =
        some (draw.2 (Fin.cast p.2.2.property (p.2.2.val.index i)))) ∧
      abscissa (∑ i, P i) = some draw.1) ↔
    (∃ a : ∀ j, ↥(signedMagnitudes (p.multiplicities j)),
      weightedLiftEvent rational anti abscissa (fun j => (a j).val) draw) := by
  classical
  choose base hbase using fun j : Fin (r - p.1.val) => allLifts (draw.2 j)
  let index : Fin r → Fin (r - p.1.val) := fun i => Fin.cast p.2.2.property (p.2.2.val.index i)
  constructor
  · rintro ⟨P, hP, hsum⟩
    have hpinned (i : Fin r) : P i = base (index i) ∨ P i = -base (index i) :=
      pairLifts _ _ _ (hP i) (hbase (index i))
    let sign (i : Fin r) : Bool := decide (P i = base (index i))
    have hsign (i : Fin r) :
        (if sign i then (1 : ℤ) else -1) • base (index i) = P i := by
      by_cases h : P i = base (index i)
      · simp [sign, h]
      · have h' := (hpinned i).resolve_left h
        simp only [sign, h, decide_false, Bool.false_eq_true, ite_false, neg_one_zsmul]
        exact h'.symm
    have hex : (∑ i, (if sign i then (1 : ℤ) else -1) • base (index i)) = ∑ i, P i :=
      Finset.sum_congr rfl fun i _ => hsign i
    obtain ⟨a, orientation, ha⟩ := (p.existsSignedSum_iff_magnitudeLifts base (∑ i, P i)).mp
      ⟨sign, hex⟩
    let family (j : Fin (r - p.1.val)) : G := if orientation j then base j else -base j
    have hlabel (j : Fin (r - p.1.val)) : abscissa (family j) = some (draw.2 j) := by
      cases h : orientation j <;> simp [family, h, negLifts, hbase]
    have hfamily : (∑ j, (a j).val • family j) = ∑ i, P i := by
      simpa [family] using ha
    exact ⟨a, family, (fun j _ => ⟨types _ _ (hlabel j), hlabel j⟩),
      hfamily.symm ▸ types _ _ hsum, hfamily.symm ▸ hsum⟩
  · rintro ⟨a, P, hP, _, hsum⟩
    let family (j : Fin (r - p.1.val)) : G := if (a j).val = 0 then base j else P j
    have hlabel (j : Fin (r - p.1.val)) : abscissa (family j) = some (draw.2 j) := by
      by_cases h : (a j).val = 0
      · simp [family, h, hbase]
      · simp [family, h, (hP j h).2]
    have hfamily : (∑ j, (a j).val • family j) = ∑ j, (a j).val • P j := by
      exact Finset.sum_congr rfl fun j _ => by
        by_cases h : (a j).val = 0 <;> simp [family, h]
    obtain ⟨sign, hsign⟩ :=
      (p.existsSignedSum_iff_magnitudeLifts family (∑ j, (a j).val • P j)).mpr
        ⟨a, fun _ => true, by simpa using hfamily⟩
    let expanded (i : Fin r) : G := (if sign i then (1 : ℤ) else -1) • family (index i)
    have hlift (i : Fin r) : abscissa (expanded i) = some (draw.2 (index i)) := by
      cases hs : sign i <;> simp [expanded, hs, negLifts, hlabel]
    exact ⟨expanded, hlift, hsign.symm ▸ hsum⟩

private theorem signedMagnitude_le {m a : ℕ} (ha : a ∈ signedMagnitudes m) : a ≤ m := by
  unfold signedMagnitudes at ha
  obtain ⟨sign, _, rfl⟩ := Finset.mem_image.mp ha
  calc
    _ ≤ ∑ i, (if sign i then (1 : ℤ) else -1).natAbs := Int.natAbs_sum_le _ _
    _ = m := by simp [apply_ite Int.natAbs]

include allLifts negLifts pairLifts types in
/-- Sampling bound for a concrete source with the usual lifted-sum
characterization, once its two point group bounds and torsion bound hold. -/
theorem solutionProjectionTailBoundedDensity_of_liftedSource
    [Field F] [Fintype F] [DecidableEq F] [Fintype rational] [Fintype anti]
    (r C : ℕ) (hr : 5 ≤ r) (hC : C ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * Fintype.card F)
    (sourceAt : F → MvPolynomial (Fin r) F)
    (sourceSpec : ∀ (t : F) (x : Fin r → F), MvPolynomial.eval x (sourceAt t) = 0 ↔
      ∃ P : Fin r → G, (∀ i, abscissa (P i) = some (x i)) ∧ abscissa (∑ i, P i) = some t)
    (disjoint : Disjoint rational anti)
    (hA : Fintype.card rational ≤ paperHasseUpper (Fintype.card F))
    (hB : Fintype.card anti ≤ paperHasseUpper (Fintype.card F))
    (torsion : ∀ (b : Bool) (n : ℕ), n ≠ 0 → n ≤ r → ∀ Q : G,
      Nat.card {P : liftGroup rational anti b // n • (P : G) = Q} ≤ r ^ 2) :
    uniformProbability (fun draw : OrderedSample F (paperGridSize r) =>
      r ^ 4 ≤ (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card)
        ≤ 12 * (C : ℚ) / (r : ℚ) ^ 3 := by
  classical
  apply solutionProjectionTailBoundedDensity_of_magnitudeEvents r C hr hC density sourceAt
    (evaluationZeroPermutationInvariant_of_lifts sourceAt abscissa some sourceSpec)
    (fun p a => weightedLiftEvent rational anti abscissa (fun j => (a j).val))
  · intro p draw
    unfold evaluateProfile
    rw [sourceSpec]
    exact liftedProfile_iff_weightedLiftEvents rational anti abscissa allLifts negLifts
      pairLifts types p draw
  · intro p a
    have hF : Fintype.card F ≤ paperHasseUpper (Fintype.card F) := by
      unfold paperHasseUpper
      omega
    have hmax (i : Fin (r - p.1.val)) : (a i).val ≤ r := by
      apply (signedMagnitude_le (a i).property).trans
      exact (Finset.single_le_sum (f := p.multiplicities) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq (CountedGridProfile.sum_multiplicities p)
    let : Inhabited F := ⟨0⟩
    exact weightedLiftEvent_rawCount rational anti disjoint hF hA hB _ hmax torsion abscissa

private theorem multiplicityDefect_bound {N r : ℕ} (p : CountedGridProfile N r)
    (a : ∀ j, ↥(signedMagnitudes (p.multiplicities j))) :
    (Finset.univ.filter fun i => 1 < (a i).val).card ≤ p.1.val := by
  classical
  let s := Finset.univ.filter fun i => 1 < (a i).val
  have hcount : s.card ≤ ∑ i, (p.multiplicities i - 1) := by
    calc
      s.card = ∑ _i ∈ s, 1 := by simp
      _ ≤ ∑ i ∈ s, (p.multiplicities i - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have ha : 1 < (a i).val := (Finset.mem_filter.mp hi).2
        have hb := signedMagnitude_le (a i).property
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (by simp)
  have hsum : (∑ i, (p.multiplicities i - 1)) + (r - p.1.val) = r := by
    calc
      _ = (∑ i, (p.multiplicities i - 1)) + ∑ _i : Fin (r - p.1.val), 1 := by simp
      _ = ∑ i, p.multiplicities i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (p.multiplicities_pos i)
      _ = r := p.sum_multiplicities
  have := p.1.isLt
  change s.card ≤ _
  omega

private theorem perMagnitudeProbabilityBound_noTorsion {F : Type*} [Fintype F] {j d L : ℕ}
    (event : OrderedSample F j → Prop) (hj : 0 < j)
    (hL : L ^ j ≤ 2 * (Fintype.card F).descFactorial j) (hsmall : 2 ^ (j + 1) ≤ L)
    (hcount : Nat.card {x // event x} ≤ 2 ^ (d + 1) * L ^ j + 2 ^ (j + 1) * L ^ (j - 1)) :
    uniformProbability event ≤ (6 / (Fintype.card F : ℚ)) * 2 ^ d := by
  have hmixed : 2 ^ (j + 1) * L ^ (j - 1) ≤ L ^ j := by
    calc
      _ ≤ L * L ^ (j - 1) := Nat.mul_le_mul_right _ hsmall
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hj)]
  have hraw : Nat.card {x // event x} ≤ (6 * 2 ^ d) * (Fintype.card F).descFactorial j := by
    calc
      _ ≤ 2 ^ (d + 1) * L ^ j + L ^ j := hcount.trans (Nat.add_le_add_left hmixed _)
      _ = (2 ^ (d + 1) + 1) * L ^ j := by ring
      _ ≤ (3 * 2 ^ d) * L ^ j := Nat.mul_le_mul_right _ (by
        rw [pow_succ]
        have : 0 < (2 : ℕ) ^ d := by positivity
        omega)
      _ ≤ (3 * 2 ^ d) * (2 * (Fintype.card F).descFactorial j) := Nat.mul_le_mul_left _ hL
      _ = _ := by ring
  unfold uniformProbability
  rw [card_orderedSample, Nat.cast_mul, mul_comm (Fintype.card F : ℚ), ← div_div]
  by_cases ha : (Fintype.card F).descFactorial j = 0
  · simp only [ha, Nat.cast_zero, div_zero, zero_div]
    positivity
  · have haQ : (0 : ℚ) < (Fintype.card F).descFactorial j := by
      exact_mod_cast (Nat.pos_of_ne_zero ha)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ haQ).2
    exact_mod_cast hraw

private theorem paperGridFour_defect_guard {r : ℕ} (hr : 7 ≤ r) :
    2 * 4 * r * (r - 1) ≤ paperGridSize r := by
  have hpow (k : ℕ) (hk : 6 ≤ k) : 8 * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  change 2 * 4 * r * (r - 1) ≤ r * 2 ^ (r - 1)
  calc
    _ = r * (8 * (r - 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hpow _ (by omega))

include allLifts negLifts pairLifts types in
/-- A collision-aware profile count avoids elliptic torsion estimates. -/
theorem solutionProjectionTailBoundedDensity_of_liftedSource_noTorsion
    [Field F] [Fintype F] [DecidableEq F] [Fintype rational] [Fintype anti]
    (r C : ℕ) (hr : 7 ≤ r) (hC : C ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * Fintype.card F)
    (sourceAt : F → MvPolynomial (Fin r) F)
    (sourceSpec : ∀ (t : F) (x : Fin r → F), MvPolynomial.eval x (sourceAt t) = 0 ↔
      ∃ P : Fin r → G, (∀ i, abscissa (P i) = some (x i)) ∧ abscissa (∑ i, P i) = some t)
    (disjoint : Disjoint rational anti)
    (hA : Fintype.card rational ≤ paperHasseUpper (Fintype.card F))
    (hB : Fintype.card anti ≤ paperHasseUpper (Fintype.card F)) :
    uniformProbability (fun draw : OrderedSample F (paperGridSize r) =>
      r ^ 4 ≤ (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card)
        ≤ 12 * (C : ℚ) / (r : ℚ) ^ 3 := by
  classical
  let p := Fintype.card F
  let L := paperHasseUpper p
  let N := paperGridSize r
  have hr' : 5 ≤ r := by omega
  have hrp : 0 < r := by omega
  have hN : 0 < N := by unfold N paperGridSize; positivity
  obtain ⟨_, hgrid, _, _⟩ := paperDensityGuards p r C hr' hC density
  have hq : (0 : ℚ) < p := by exact_mod_cast hN.trans_le hgrid
  have hF : p ≤ L := by unfold L paperHasseUpper; omega
  let : Inhabited F := ⟨0⟩
  have sampleNonempty (j : ℕ) (hj : j ≤ p) : Nonempty (OrderedSample F j) := by
    apply Fintype.card_pos_iff.mp
    rw [card_orderedSample]
    apply Nat.mul_pos Fintype.card_pos
    exact Nat.pos_of_ne_zero (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr hj))
  let : Nonempty (OrderedSample F N) := sampleNonempty N hgrid
  have symm := evaluationZeroPermutationInvariant_of_lifts sourceAt abscissa some sourceSpec
  have hlocal (profile : CountedGridProfile N r) :
      uniformProbability (fun draw : OrderedSample F N =>
        profile ∈ solutionProfiles draw (sourceAt draw.1)) ≤ (6 / (p : ℚ)) * 4 ^ profile.1.val := by
    let j := r - profile.1.val
    have hz : 0 < j := Nat.sub_pos_of_lt profile.1.isLt
    have hjr : j ≤ r := Nat.sub_le _ _
    have hjN : j ≤ N := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding profile.select
    let : Nonempty (OrderedSample F j) := sampleNonempty j (hjN.trans hgrid)
    obtain ⟨_, hL, hmix⟩ := paperProfileNumericGuards p r C j hr' hC hjr density
    have hmix' : 2 ^ (j + 1) ≤ L := by
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans hmix
    let E (a : ∀ i, ↥(signedMagnitudes (profile.multiplicities i))) :=
      weightedLiftEvent rational anti abscissa (fun i => (a i).val)
    have hevent : (fun draw : OrderedSample F N => profile ∈ solutionProfiles draw (sourceAt draw.1)) =
        (fun draw => ∃ a, E a draw) ∘ restrictSample profile.select := by
      funext draw
      apply propext
      rw [mem_solutionProfiles_iff draw sourceAt profile]
      unfold evaluateProfile
      rw [sourceSpec]
      exact liftedProfile_iff_weightedLiftEvents rational anti abscissa allLifts negLifts
        pairLifts types profile (restrictSample profile.select draw)
    rw [hevent, restrictionProbability profile.select hgrid]
    have h := profileProbabilityOfMagnitudes profile.multiplicities profile.multiplicities_pos
      profile.sum_multiplicities E ((6 / (p : ℚ)) * 2 ^ profile.1.val) (by positivity)
      (fun a => perMagnitudeProbabilityBound_noTorsion (E a) hz hL hmix'
        (weightedLiftEvent_rawCount_noTorsion rational anti disjoint hF hA hB _
          (multiplicityDefect_bound profile a) abscissa))
    have hdiff : r - j = profile.1.val := by dsimp [j]; omega
    rw [hdiff] at h
    convert h using 1
    rw [mul_assoc, ← mul_pow]
    norm_num
  have hevent : (fun draw : OrderedSample F N =>
      r ^ 4 ≤ (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card) =
      (fun draw => r ^ 4 ≤ ((solutionProfiles draw (sourceAt draw.1)).biUnion
        CountedGridProfile.support).card) := by
    funext draw
    apply propext
    rw [solutionProjection_eq_solutionProfiles hrp draw (sourceAt draw.1) (symm draw.1),
      Finset.card_map]
  rw [hevent]
  have ht := profileProjectionTailWeighted N r hN hrp 4 (paperGridFour_defect_guard hr)
    (fun draw => solutionProfiles draw (sourceAt draw.1)) p hq 6 (by positivity) hlocal
  have hratio : (N : ℚ) ^ r / r.factorial / p ≤ C := by
    apply (div_le_iff₀ hq).2
    apply (div_le_iff₀ (show (0 : ℚ) < r.factorial by positivity)).2
    exact_mod_cast (show N ^ r ≤ C * p * r.factorial by convert density using 1; ring)
  apply ht.trans
  norm_num
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)

end Projection

section ConcreteProjection

open WeierstrassCurve

variable {F K : Type u} [Field F] [Fintype F] [DecidableEq F] [Field K] [Algebra F K]
  [DecidableEq K] [IsAlgClosed K]

/-- The solution projection in the original grid law for the actual
recursive summation polynomial, using the base Hasse and geometric torsion bounds. -/
theorem recursiveSemaevProjectionTail_of_hasse_and_torsion
    (W : Affine F) [(Affine.baseChange W K).IsElliptic]
    (n C : ℕ) (hr : 5 ≤ n + 1) (hC : C ≤ n + 1)
    (density : paperGridSize (n + 1) ^ (n + 1) ≤ C * (n + 1).factorial * Fintype.card F)
    (odd : Odd (Nat.card (Affine.baseChange W F).Point))
    (hasse : |(Nat.card (Affine.baseChange W F).Point : ℝ) -
      ((Fintype.card F : ℝ) + 1)| ≤ 2 * Real.sqrt (Fintype.card F))
    (geometricTorsion : ∀ m : ℕ, m ≠ 0 → m ≤ n + 1 →
      Finite {P : (Affine.baseChange W K).Point // m • P = 0} ∧
      Nat.card {P : (Affine.baseChange W K).Point // m • P = 0} ≤ m ^ 2) :
    uniformProbability (fun draw : OrderedSample F (paperGridSize (n + 1)) =>
      (n + 1) ^ 4 ≤ (solutionProjection (sampleGrid draw) (recursiveSemaevAt n W draw.1)).card)
        ≤ 12 * (C : ℚ) / ((n + 1 : ℕ) : ℚ) ^ 3 := by
  let A := frobeniusFixed (K := K) W
  let B := frobeniusAntifixed (K := K) W
  obtain ⟨hfinA, hfinB⟩ := frobeniusGroups_finite (K := K) W odd
  let : Finite A := hfinA
  let : Finite B := hfinB
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  obtain ⟨hA, hB⟩ := frobeniusGroups_bounds_of_hasse (K := K) W odd hasse
  apply solutionProjectionTailBoundedDensity_of_liftedSource A B (baseAbscissa W)
    (baseAbscissa_surj W) baseAbscissa_neg baseAbscissa_pair baseAbscissa_type
    (n + 1) C hr hC density (recursiveSemaevAt n W) (recursiveSemaevAt_zero_iff_lifted W n)
    (frobeniusGroups_disjoint W odd)
  · rw [← Nat.card_eq_fintype_card]
    exact hA
  · rw [← Nat.card_eq_fintype_card]
    exact hB
  · intro b m hm hmn T
    obtain ⟨hfinite, hbound⟩ := geometricTorsion m hm hmn
    let : Finite {P : (Affine.baseChange W K).Point // m • P = 0} := hfinite
    exact (subgroupMultiplicationFibreBound (liftGroup A B b) m T).trans
      (hbound.trans (Nat.pow_le_pow_left hmn _))

/-- The same projection bound for the actual source, from Hasse alone. -/
theorem recursiveSemaevProjectionTail_of_hasse
    (W : Affine F) [(Affine.baseChange W K).IsElliptic]
    (n C : ℕ) (hr : 7 ≤ n + 1) (hC : C ≤ n + 1)
    (density : paperGridSize (n + 1) ^ (n + 1) ≤ C * (n + 1).factorial * Fintype.card F)
    (odd : Odd (Nat.card (Affine.baseChange W F).Point))
    (hasse : |(Nat.card (Affine.baseChange W F).Point : ℝ) -
      ((Fintype.card F : ℝ) + 1)| ≤ 2 * Real.sqrt (Fintype.card F)) :
    uniformProbability (fun draw : OrderedSample F (paperGridSize (n + 1)) =>
      (n + 1) ^ 4 ≤ (solutionProjection (sampleGrid draw) (recursiveSemaevAt n W draw.1)).card)
        ≤ 12 * (C : ℚ) / ((n + 1 : ℕ) : ℚ) ^ 3 := by
  let A := frobeniusFixed (K := K) W
  let B := frobeniusAntifixed (K := K) W
  obtain ⟨hfinA, hfinB⟩ := frobeniusGroups_finite (K := K) W odd
  let : Finite A := hfinA
  let : Finite B := hfinB
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  obtain ⟨hA, hB⟩ := frobeniusGroups_bounds_of_hasse (K := K) W odd hasse
  apply solutionProjectionTailBoundedDensity_of_liftedSource_noTorsion A B (baseAbscissa W)
    (baseAbscissa_surj W) baseAbscissa_neg baseAbscissa_pair baseAbscissa_type
    (n + 1) C hr hC density (recursiveSemaevAt n W) (recursiveSemaevAt_zero_iff_lifted W n)
    (frobeniusGroups_disjoint W odd)
  · rw [← Nat.card_eq_fintype_card]
    exact hA
  · rw [← Nat.card_eq_fintype_card]
    exact hB

/-- The projection bound on the literal unordered-grid and independent-target law. -/
theorem recursiveSemaevProjectionTail_unordered_of_hasse
    (W : Affine F) [(Affine.baseChange W K).IsElliptic]
    (n C : ℕ) (hr : 7 ≤ n + 1) (hC : C ≤ n + 1)
    (density : paperGridSize (n + 1) ^ (n + 1) ≤ C * (n + 1).factorial * Fintype.card F)
    (odd : Odd (Nat.card W.Point))
    (hasse : |(Nat.card W.Point : ℝ) - ((Fintype.card F : ℝ) + 1)| ≤
      2 * Real.sqrt (Fintype.card F)) :
    uniformProbability (fun draw : UnorderedSample F (paperGridSize (n + 1)) =>
      (n + 1) ^ 4 ≤ (solutionProjection draw.2.val (recursiveSemaevAt n W draw.1)).card)
        ≤ 12 * (C : ℚ) / ((n + 1 : ℕ) : ℚ) ^ 3 := by
  rw [← forgetGridOrderProbability]
  exact recursiveSemaevProjectionTail_of_hasse (K := K) W n C hr hC density
    (by simpa only [baseChangeSelfPointCard] using odd)
    (by simpa only [baseChangeSelfPointCard] using hasse)

end ConcreteProjection

end SemaevLastFall
