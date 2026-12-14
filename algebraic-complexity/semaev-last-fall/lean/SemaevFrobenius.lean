module

public import SemaevRecursiveSource
public import SemaevSampling
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! Frobenius and base-field abscissas for the sampling argument. -/

@[expose] public section

namespace SemaevLastFall

open WeierstrassCurve
open Polynomial
open scoped BigOperators

section Frobenius

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Values fixed by the finite-base Frobenius are exactly base-field values. -/
theorem frobeniusFieldFixedIff (x : K) :
    FiniteField.frobeniusAlgHom F K x = x ↔ ∃ a : F, algebraMap F K a = x := by
  classical
  let p : F[X] := X ^ Fintype.card F - X
  have hd : p.natDegree = Fintype.card F := by
    change (X ^ Fintype.card F - X : F[X]).natDegree = _
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt,
      Polynomial.natDegree_X_pow]
    simpa only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] using
      (Fintype.one_lt_card : 1 < Fintype.card F)
  have hn : p ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hd
    have hc : 0 < Fintype.card F := Fintype.card_pos
    omega
  have hs : p.Splits := by
    rw [Polynomial.splits_iff_card_roots, hd]
    simp [p, FiniteField.roots_X_pow_card_sub_X]
  constructor
  · intro hx
    have hz : Polynomial.eval₂ (algebraMap F K) x p = 0 := by
      simpa [p, FiniteField.frobeniusAlgHom_apply] using sub_eq_zero.mpr hx
    have hh := (Polynomial.mem_roots_map_of_injective (algebraMap F K).injective hn).mpr hz
    rw [hs.roots_map, Multiset.mem_map] at hh
    obtain ⟨a, _, ha⟩ := hh
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact (FiniteField.frobeniusAlgHom F K).commutes a

variable [DecidableEq F] [DecidableEq K]

omit [Fintype F] [DecidableEq F] in
theorem baseChangeSelfPointCard (W : Affine F) :
    Nat.card (Affine.baseChange W F).Point = Nat.card W.Point := by
  change Nat.card (W.map (algebraMap F F)).toAffine.Point = _
  rw [Algebra.algebraMap_self]
  exact congrArg (fun V : WeierstrassCurve F => Nat.card V.toAffine.Point)
    (WeierstrassCurve.map_id W)

/-- The finite-base Frobenius acting on the elliptic curve point group. -/
noncomputable def ellipticFrobenius (W : Affine F) : (Affine.baseChange W K).Point →+ (Affine.baseChange W K).Point :=
  Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom F K)

/-- The rational subgroup inside the point group of the base change. -/
noncomputable def frobeniusFixed (W : Affine F) : AddSubgroup (Affine.baseChange W K).Point :=
  AddMonoidHom.ker ((ellipticFrobenius (K := K) W) - AddMonoidHom.id _)

/-- The points on which Frobenius acts as negation. -/
noncomputable def frobeniusAntifixed (W : Affine F) : AddSubgroup (Affine.baseChange W K).Point :=
  AddMonoidHom.ker ((ellipticFrobenius (K := K) W) + AddMonoidHom.id _)

omit [DecidableEq F] in
theorem mem_frobeniusFixed_iff {W : Affine F} (P : (Affine.baseChange W K).Point) :
    P ∈ frobeniusFixed W ↔ ellipticFrobenius W P = P := by
  unfold frobeniusFixed
  simp [sub_eq_zero]

omit [DecidableEq F] in
theorem mem_frobeniusAntifixed_iff {W : Affine F} (P : (Affine.baseChange W K).Point) :
    P ∈ frobeniusAntifixed W ↔ ellipticFrobenius W P = -P := by
  unfold frobeniusAntifixed
  simp [eq_neg_iff_add_eq_zero]

omit [DecidableEq F] in
theorem pointAbscissa_frobenius {W : Affine F} (P : (Affine.baseChange W K).Point) :
    pointAbscissa (ellipticFrobenius W P) =
      (pointAbscissa P).map (FiniteField.frobeniusAlgHom F K) := by
  cases P <;> rfl

omit [DecidableEq F] in
/-- An affine lift of a base-field label is fixed or anti-fixed. -/
theorem frobenius_type_of_affine_label {W : Affine F} (P : (Affine.baseChange W K).Point) (x : F)
    (h : pointAbscissa P = some (algebraMap F K x)) :
    P ∈ frobeniusFixed W ∨ P ∈ frobeniusAntifixed W := by
  rw [mem_frobeniusFixed_iff, mem_frobeniusAntifixed_iff]
  apply (pointAbscissaEqIff _ _).mp
  rw [pointAbscissa_frobenius, h, Option.map_some, AlgHom.commutes]

omit [DecidableEq F] in
/-- Every fixed or anti-fixed nonidentity point has a base-field abscissa. -/
theorem affine_label_of_frobenius_type {W : Affine F} (P : (Affine.baseChange W K).Point) (hP : P ≠ 0)
    (h : P ∈ frobeniusFixed W ∨ P ∈ frobeniusAntifixed W) :
    ∃ x : F, pointAbscissa P = some (algebraMap F K x) := by
  have heq : pointAbscissa (ellipticFrobenius W P) = pointAbscissa P := by
    rcases h with hh | hh
    · rw [(mem_frobeniusFixed_iff P).mp hh]
    · rw [(mem_frobeniusAntifixed_iff P).mp hh, pointAbscissaNeg]
  rw [pointAbscissa_frobenius] at heq
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hxy =>
    have hfix : FiniteField.frobeniusAlgHom F K x = x := Option.some.inj heq
    obtain ⟨x₀, hx₀⟩ := (frobeniusFieldFixedIff x).mp hfix
    exact ⟨x₀, congrArg some hx₀.symm⟩

/-- Frobenius-fixed points are literally the base-field points after base change. -/
noncomputable def frobeniusFixedEquiv (W : Affine F) :
    (Affine.baseChange W F).Point ≃ (frobeniusFixed (K := K) W) :=
  Equiv.ofBijective
    (fun P => ⟨Affine.Point.baseChange (W' := W) F K P,
      (mem_frobeniusFixed_iff _).mpr
        (Affine.Point.map_baseChange (W' := W) (FiniteField.frobeniusAlgHom F K) P)⟩)
    ⟨fun _ _ h => (Affine.Point.map_injective (W' := W) (Algebra.ofId F K))
        (congrArg (fun z : frobeniusFixed (K := K) W => z.val) h),
      fun ⟨P, hP⟩ => by
        apply (mem_frobeniusFixed_iff P).mp at hP
        cases P with
        | zero => exact ⟨0, rfl⟩
        | some x y hxy =>
          have hcoords := Affine.Point.some.inj hP
          obtain ⟨a, ha⟩ := (frobeniusFieldFixedIff x).mp hcoords.1
          obtain ⟨b, hb⟩ := (frobeniusFieldFixedIff y).mp hcoords.2
          have hab : (Affine.baseChange W F).Nonsingular a b := by
            apply (W.baseChange_nonsingular (Algebra.ofId F K).injective a b).mp
            simpa only [Algebra.ofId_apply, ha, hb] using hxy
          refine ⟨.some a b hab, Subtype.ext ?_⟩
          change Affine.Point.some (algebraMap F K a) (algebraMap F K b) _ =
            Affine.Point.some x y hxy
          simp [ha, hb]⟩

/-- Odd order of the base-point group gives disjoint fixed and anti-fixed groups. -/
theorem frobeniusGroups_disjoint (W : Affine F) (hodd : Odd (Nat.card (Affine.baseChange W F).Point)) :
    Disjoint (frobeniusFixed (K := K) W) (frobeniusAntifixed W) := by
  rw [disjoint_iff]
  apply bot_unique
  intro P hP
  have hf : P ∈ frobeniusFixed (K := K) W := hP.1
  have ha : P ∈ frobeniusAntifixed (K := K) W := hP.2
  change P = 0
  exact fixedAndAntifixed_eq_zero (frobeniusFixed (K := K) W)
    (Nat.card_congr (frobeniusFixedEquiv (K := K) W) ▸ hodd)
    (ellipticFrobenius W) P hf
    ((mem_frobeniusFixed_iff P).mp hf) ((mem_frobeniusAntifixed_iff P).mp ha)


/-- Return the base-field abscissa when it exists. -/
noncomputable def baseAbscissa (W : Affine F) (P : (Affine.baseChange W K).Point) : Option F := by
  classical
  exact if h : ∃ x : F, pointAbscissa P = some (algebraMap F K x) then some h.choose else none

omit [DecidableEq F] in
theorem baseAbscissa_eq_some_iff {W : Affine F} (P : (Affine.baseChange W K).Point) (x : F) :
    baseAbscissa W P = some x ↔ pointAbscissa P = some (algebraMap F K x) := by
  classical
  unfold baseAbscissa
  by_cases h : ∃ a : F, pointAbscissa P = some (algebraMap F K a)
  · simp only [h, dite_true, Option.some.injEq]
    constructor
    · intro he
      rw [← he]
      exact h.choose_spec
    · intro he
      exact (algebraMap F K).injective (Option.some.inj (h.choose_spec.symm.trans he))
  · simp [h, show pointAbscissa P ≠ some (algebraMap F K x) from fun he => h ⟨x, he⟩]

omit [DecidableEq F] in
theorem baseAbscissa_neg {W : Affine F} (P : (Affine.baseChange W K).Point) :
    baseAbscissa W (-P) = baseAbscissa W P := by
  classical
  simp only [baseAbscissa, pointAbscissaNeg]

omit [DecidableEq F] in
theorem baseAbscissa_pair {W : Affine F} (P Q : (Affine.baseChange W K).Point) (x : F)
    (hP : baseAbscissa W P = some x) (hQ : baseAbscissa W Q = some x) : P = Q ∨ P = -Q :=
  (pointAbscissaEqIff _ _).mp
    (((baseAbscissa_eq_some_iff _ _).mp hP).trans ((baseAbscissa_eq_some_iff _ _).mp hQ).symm)

omit [DecidableEq F] in
theorem baseAbscissa_type {W : Affine F} (P : (Affine.baseChange W K).Point) (x : F)
    (hx : baseAbscissa W P = some x) : P ∈ frobeniusFixed W ∨ P ∈ frobeniusAntifixed W :=
  frobenius_type_of_affine_label P x ((baseAbscissa_eq_some_iff _ _).mp hx)

private theorem existsAbscissa {K : Type*} [Field K] [IsAlgClosed K] {W : Affine K}
    [W.IsElliptic] (x : K) : ∃ P : W.Point, pointAbscissa P = some x := by
  let a := W.a₁ * x + W.a₃
  let b := x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
  let lower : K[X] := C a * X - C b
  let q : K[X] := X ^ 2 + lower
  have hlow : lower.natDegree ≤ 1 := by
    unfold lower
    exact (natDegree_sub_le_of_le
      ((natDegree_C_mul_le a X).trans natDegree_X_le) (by rw [natDegree_C])).trans (by decide)
  have hmonic : q.Monic :=
    Polynomial.monic_X_pow_add (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (hlow.trans_lt (by decide : 1 < 2))))
  have hdeg : q.natDegree = 2 := by
    unfold q
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using hlow.trans_lt (by decide : 1 < 2)
  have hnonzero : q.degree ≠ 0 := by
    rw [degree_eq_natDegree hmonic.ne_zero, hdeg]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hnonzero
  have hp : W.Nonsingular x y := by
    apply W.equation_iff_nonsingular.mp
    rw [W.equation_iff']
    simp only [Polynomial.IsRoot.def, q, lower, eval_add, eval_sub, eval_mul,
      eval_pow, eval_X, eval_C] at hy
    simpa [a, b, add_mul, add_assoc, add_sub_assoc] using hy
  exact ⟨.some x y hp, rfl⟩

omit [DecidableEq F] in
theorem baseAbscissa_surj (W : Affine F) [IsAlgClosed K] [(Affine.baseChange W K).IsElliptic]
    (x : F) : ∃ P : (Affine.baseChange W K).Point, baseAbscissa W P = some x := by
  obtain ⟨P, hP⟩ := existsAbscissa (W := Affine.baseChange W K) (algebraMap F K x)
  exact ⟨P, (baseAbscissa_eq_some_iff _ _).mpr hP⟩

private def affineBaseSet (W : Affine F) : Set (Affine.baseChange W K).Point :=
  {P | ∃ x : F, baseAbscissa W P = some x}

omit [DecidableEq F] in
private theorem existsBaseAbscissa_ne_zero (W : Affine F) (x : F) :
    baseAbscissa W (0 : (Affine.baseChange W K).Point) ≠ some x := by
  intro he
  have h := (baseAbscissa_eq_some_iff _ _).mp he
  change none = some (algebraMap F K x) at h
  simp at h

private theorem neg_ne_of_baseAbscissa (W : Affine F)
    (odd : Odd (Nat.card (Affine.baseChange W F).Point))
    (P : (Affine.baseChange W K).Point) (x : F) (hx : baseAbscissa W P = some x) :
    P ≠ -P := by
  intro he
  have hfix : P ∈ frobeniusFixed W := by
    rcases baseAbscissa_type P x hx with h | h
    · exact h
    · exact (mem_frobeniusFixed_iff P).mpr ((mem_frobeniusAntifixed_iff P).mp h |>.trans he.symm)
  have hanti : P ∈ frobeniusAntifixed W :=
    (mem_frobeniusAntifixed_iff P).mpr ((mem_frobeniusFixed_iff P).mp hfix |>.trans he)
  have hp : P ∈ (⊥ : AddSubgroup (Affine.baseChange W K).Point) :=
    (frobeniusGroups_disjoint (K := K) W odd).le_bot ⟨hfix, hanti⟩
  have hzero : P = 0 := hp
  exact existsBaseAbscissa_ne_zero W x (hzero ▸ hx)

private noncomputable def affineBaseEquiv (W : Affine F) [IsAlgClosed K]
    [(Affine.baseChange W K).IsElliptic] (odd : Odd (Nat.card (Affine.baseChange W F).Point)) :
    F × Bool ≃ affineBaseSet (K := K) W := by
  classical
  choose P hP using baseAbscissa_surj (K := K) W
  let pick (i : F × Bool) : (Affine.baseChange W K).Point := if i.2 then P i.1 else -P i.1
  have hlabel (i : F × Bool) : baseAbscissa W (pick i) = some i.1 := by
    cases h : i.2 <;> simp [pick, h, baseAbscissa_neg, hP]
  let f : F × Bool → affineBaseSet (K := K) W := fun i => ⟨pick i, ⟨i.1, hlabel i⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨x, i⟩ ⟨y, j⟩ h
    have h' : pick (x, i) = pick (y, j) :=
      congrArg (fun b : affineBaseSet (K := K) W => b.val) h
    have hx : x = y := Option.some.inj ((hlabel (x, i)).symm.trans
      ((congrArg (baseAbscissa W) h').trans (hlabel (y, j))))
    subst y
    cases i <;> cases j <;> simp [pick] at h' ⊢
    · exact (neg_ne_of_baseAbscissa W odd _ x (hP x) h'.symm).elim
    · exact (neg_ne_of_baseAbscissa W odd _ x (hP x) h').elim
  · rintro ⟨Q, x, hQ⟩
    rcases baseAbscissa_pair Q (P x) x hQ (hP x) with he | he
    · exact ⟨(x, true), Subtype.ext he.symm⟩
    · exact ⟨(x, false), Subtype.ext he.symm⟩

omit [DecidableEq F] in
private theorem frobeniusUnion (W : Affine F) :
    ((frobeniusFixed (K := K) W : Set (Affine.baseChange W K).Point) ∪
      (frobeniusAntifixed (K := K) W : Set (Affine.baseChange W K).Point)) =
      insert 0 (affineBaseSet W) := by
  ext P
  constructor
  · intro h
    by_cases he : P = 0
    · exact Set.mem_insert_iff.mpr (Or.inl he)
    · exact Set.mem_insert_iff.mpr (Or.inr (by
        obtain ⟨x, hx⟩ := affine_label_of_frobenius_type P he h
        exact ⟨x, (baseAbscissa_eq_some_iff _ _).mpr hx⟩))
  · intro h
    rcases Set.mem_insert_iff.mp h with rfl | ⟨x, hx⟩
    · exact Or.inl (AddSubgroup.zero_mem _)
    · exact baseAbscissa_type P x hx

theorem frobeniusGroups_finite (W : Affine F) [IsAlgClosed K]
    [(Affine.baseChange W K).IsElliptic] (odd : Odd (Nat.card (Affine.baseChange W F).Point)) :
    Finite (frobeniusFixed (K := K) W) ∧ Finite (frobeniusAntifixed (K := K) W) := by
  have hAffine : Finite (affineBaseSet (K := K) W) :=
    Finite.of_equiv _ (affineBaseEquiv W odd)
  have hUnion : (insert 0 (affineBaseSet (K := K) W)).Finite :=
    (Set.toFinite _).insert _
  rw [← frobeniusUnion W] at hUnion
  exact ⟨(hUnion.subset Set.subset_union_left).to_subtype,
    (hUnion.subset Set.subset_union_right).to_subtype⟩

/-- The base-field abscissas give two lifts each. The groups
partition these lifts and each contains the identity. -/
theorem frobeniusGroups_card_add (W : Affine F) [IsAlgClosed K]
    [(Affine.baseChange W K).IsElliptic] (odd : Odd (Nat.card (Affine.baseChange W F).Point)) :
    Nat.card (frobeniusFixed (K := K) W) + Nat.card (frobeniusAntifixed (K := K) W) =
      2 * Fintype.card F + 2 := by
  classical
  have hAffine : Finite (affineBaseSet (K := K) W) :=
    Finite.of_equiv _ (affineBaseEquiv W odd)
  obtain ⟨hfix, hanti⟩ := frobeniusGroups_finite (K := K) W odd
  let A : Set (Affine.baseChange W K).Point := ↑(frobeniusFixed (K := K) W)
  let B : Set (Affine.baseChange W K).Point := ↑(frobeniusAntifixed (K := K) W)
  have hinter : A ∩ B = {0} := by
    ext P
    constructor
    · intro h
      have hp : P ∈ (⊥ : AddSubgroup (Affine.baseChange W K).Point) :=
        (frobeniusGroups_disjoint (K := K) W odd).le_bot h
      exact hp
    · intro h
      have he : P = 0 := h
      subst P
      exact ⟨AddSubgroup.zero_mem _, AddSubgroup.zero_mem _⟩
  have hzero : (0 : (Affine.baseChange W K).Point) ∉ affineBaseSet W := by
    rintro ⟨x, hx⟩
    exact existsBaseAbscissa_ne_zero W x hx
  have haff : (affineBaseSet (K := K) W).ncard = 2 * Fintype.card F := by
    rw [← Nat.card_coe_set_eq]
    have h := Nat.card_congr (affineBaseEquiv (K := K) W odd)
    simpa [Nat.card_eq_fintype_card, Nat.mul_comm] using h.symm
  have hsum := Set.ncard_union_add_ncard_inter A B (Set.toFinite A) (Set.toFinite B)
  rw [show A ∪ B = insert 0 (affineBaseSet (K := K) W) from frobeniusUnion W,
    Set.ncard_insert_of_notMem hzero, hinter, Set.ncard_singleton, haff] at hsum
  change 2 * Fintype.card F + 1 + 1 = _ at hsum
  simpa [A, B, ← Nat.card_coe_set_eq] using hsum.symm

/-- One Hasse estimate on the base curve controls both Frobenius subgroups. -/
theorem frobeniusGroups_bounds_of_hasse (W : Affine F) [IsAlgClosed K]
    [(Affine.baseChange W K).IsElliptic] (odd : Odd (Nat.card (Affine.baseChange W F).Point))
    (hasse : |(Nat.card (Affine.baseChange W F).Point : ℝ) -
      ((Fintype.card F : ℝ) + 1)| ≤ 2 * Real.sqrt (Fintype.card F)) :
    Nat.card (frobeniusFixed (K := K) W) ≤ paperHasseUpper (Fintype.card F) ∧
      Nat.card (frobeniusAntifixed (K := K) W) ≤ paperHasseUpper (Fintype.card F) := by
  have hfixed := Nat.card_congr (frobeniusFixedEquiv (K := K) W)
  have htotal := frobeniusGroups_card_add (K := K) W odd
  have htotalR : (Nat.card (Affine.baseChange W F).Point : ℝ) +
      (Nat.card (frobeniusAntifixed (K := K) W) : ℝ) = 2 * (Fintype.card F : ℝ) + 2 := by
    rw [hfixed]
    exact_mod_cast htotal
  obtain ⟨hl, hu⟩ := abs_le.mp hasse
  constructor
  · rw [← hfixed]
    exact paperHasseUpper_of_real _ _ (by linarith)
  · exact paperHasseUpper_of_real _ _ (by linarith)

end Frobenius

section RecursiveSource

universe u

variable {F K : Type u} [Field F] [Fintype F] [Field K] [Algebra F K] [DecidableEq K]

theorem recursiveSemaevAt_zero_iff_lifted (W : Affine F) [IsAlgClosed K]
    [(Affine.baseChange W K).IsElliptic] (n : ℕ) (t : F) (x : Fin (n + 1) → F) :
    MvPolynomial.eval x (recursiveSemaevAt n W t) = 0 ↔
      ∃ P : Fin (n + 1) → (Affine.baseChange W K).Point,
        (∀ i, baseAbscissa W (P i) = some (x i)) ∧ baseAbscissa W (∑ i, P i) = some t := by
  let : (WeierstrassCurve.map W (algebraMap F K)).IsElliptic :=
    ‹(Affine.baseChange W K).IsElliptic›
  rw [recursiveSemaevAt_eval]
  have hinj := (algebraMap F K).injective
  rw [← hinj.eq_iff, map_zero, MvPolynomial.eval₂_comp, Fin.comp_snoc]
  rw [recursiveSemaevAffineEval₂ZeroIffSignedSum]
  have hsnoc : (fun i : Fin (n + 2) =>
      some (Fin.snoc (α := fun _ => K) ((algebraMap F K) ∘ x) (algebraMap F K t) i)) =
      Fin.snoc (α := fun _ => Option K) (fun i => some (algebraMap F K (x i)))
        (some (algebraMap F K t)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [hsnoc, signedSumZeroSnoc]
  simp only [pointAbscissaNeg, baseAbscissa_eq_some_iff]
  constructor <;> rintro ⟨P, hP, hsum⟩ <;> exact ⟨P, hP, hsum⟩

end RecursiveSource

end SemaevLastFall
