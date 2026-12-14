module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The determinant specialization for Semaev systems

This file proves the signed-count calculation, denominator clearing,
and evaluation rank arguments for the specialization in Lemma 5.
It also constructs explicit pole points and fixed-sum affine blocks
over Laurent series using Mathlib's elliptic-curve group law.
-/

@[expose] public section

namespace SemaevLastFall

open scoped BigOperators Matrix

section SignedCounts

variable {B R : Type*} [Fintype B] [Fintype R]

/-- A grid has blocks of equal size and a disjoint set of reserve labels. -/
abbrev BlockLabel (B R : Type*) (r : ℕ) := (B × Fin r) ⊕ R

/-- Aggregate all signed occurrences of a label, including repeats. -/
noncomputable def signedCount {L : Type*} {r : ℕ} (tuple : Fin r → L)
    (sign : Fin r → ℤ) (label : L) : ℤ := by
  classical
  exact ∑ j, if tuple j = label then sign j else 0

theorem signedCountBudget {L : Type*} [Fintype L] {r : ℕ} (tuple : Fin r → L)
    (sign : Fin r → ℤ) (signUnit : ∀ j, (sign j).natAbs = 1) :
    (∑ l, (signedCount tuple sign l).natAbs) ≤ r := by
  classical
  calc
    (∑ l, (signedCount tuple sign l).natAbs) ≤
        ∑ l, ∑ j, (if tuple j = l then sign j else 0).natAbs :=
      Finset.sum_le_sum fun l _ => Int.natAbs_sum_le _ _
    _ = r := by
      rw [Finset.sum_comm]
      simp [apply_ite Int.natAbs, signUnit]

/-- A nonzero signed count needs at least one occurrence. -/
theorem occursOfSignedCountNeZero {L : Type*} {r : ℕ} (tuple : Fin r → L)
    (sign : Fin r → ℤ) {label : L} (nonzero : signedCount tuple sign label ≠ 0) :
    ∃ j, tuple j = label := by
  classical
  by_contra! absent
  exact nonzero (by simp [signedCount, absent])

/-- A unit signed sum, with total absolute value at most one, has one nonzero summand. -/
theorem uniqueUnitSummand (c : B → ℤ) {ε : ℤ} (unit : ε.natAbs = 1)
    (target : ∑ b, c b = ε) (budget : (∑ b, (c b).natAbs) ≤ 1) :
    ∃ b, c b = ε ∧ ∀ h, h ≠ b → c h = 0 := by
  classical
  have nonzero : ∃ b, c b ≠ 0 := by
    by_contra! absent
    simp [absent, ← target] at unit
  obtain ⟨b, hb⟩ := nonzero
  have hb' : 0 < (c b).natAbs := Nat.pos_of_ne_zero (Int.natAbs_eq_zero.not.mpr hb)
  have remaining : (∑ h ∈ Finset.univ.erase b, (c h).natAbs) = 0 := by
    have split := Finset.sum_erase_add Finset.univ (fun h => (c h).natAbs) (Finset.mem_univ b)
    omega
  have only (h : B) (different : h ≠ b) : c h = 0 := by
    apply Int.natAbs_eq_zero.mp
    have le : (c h).natAbs ≤ ∑ i ∈ Finset.univ.erase b, (c i).natAbs :=
      Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
    omega
  have restZero : (∑ h ∈ Finset.univ.erase b, c h) = 0 :=
    Finset.sum_eq_zero fun h mem => only h (Finset.mem_erase.mp mem).1
  have split := Finset.sum_erase_add Finset.univ c (Finset.mem_univ b)
  exact ⟨b, by simpa [restZero, target] using split, only⟩

/-- The signed counts after comparison with independent point parameters.
If all counts within a block agree and the target exponent is a unit,
every one of the tuple's positions is needed for a single block. -/
theorem occurrencesExhaustBlock {r : ℕ} (positive : 0 < r)
    (tuple : Fin r → BlockLabel B R r) (sign : Fin r → ℤ)
    (signUnit : ∀ j, (sign j).natAbs = 1) (c : B → ℤ) {ε : ℤ} (unit : ε.natAbs = 1)
    (target : ∑ b, c b = ε)
    (blockCounts : ∀ b j, signedCount tuple sign (.inl (b, j)) = c b) :
    ∃ b, (∀ j, ∃ k, tuple j = .inl (b, k)) ∧
      (∀ k, ∃ j, tuple j = .inl (b, k)) := by
  classical
  have budget : r * (∑ b, (c b).natAbs) ≤ r := by
    have all := signedCountBudget tuple sign signUnit
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at all
    simp_rw [blockCounts] at all
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at all
    rw [Finset.mul_sum]
    exact (Nat.le_add_right _ _).trans all
  obtain ⟨b, hb, _⟩ := uniqueUnitSummand c unit target
    (Nat.le_of_mul_le_mul_left (by simpa using budget) positive)
  have each (j : Fin r) : ∃ i, tuple i = .inl (b, j) := by
    apply occursOfSignedCountNeZero tuple sign
    rw [blockCounts, hb]
    exact Int.natAbs_eq_zero.not.mp (by simp [unit])
  let chosen : Fin r → BlockLabel B R r := fun j => .inl (b, j)
  have injective : Function.Injective chosen := by
    intro j k eq
    simpa [chosen] using eq
  have subset : Finset.univ.image chosen ⊆ Finset.univ.image tuple := by
    intro x mem
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨i, hi⟩ := each j
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have same := Finset.eq_of_subset_of_card_le subset (by
    rw [Finset.card_image_of_injective _ injective]
    exact Finset.card_image_le)
  refine ⟨b, ?_, each⟩
  intro i
  have mem : tuple i ∈ Finset.univ.image tuple := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [← same] at mem
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp mem
  exact ⟨j, hj.symm⟩

end SignedCounts

section GenericBlock

variable {B R G : Type*} [Fintype B] [Fintype R] [AddCommGroup G]

/-- The last label of a block is forced by the fixed-sum equation. -/
def pointOfLabel {r : ℕ} (T : G) (free : B → Fin r → G) (reserve : R → G) :
    BlockLabel B R (r+1) → G
  | .inl (b, j) => Fin.lastCases (T - ∑ i, free b i) (free b) j
  | .inr h => reserve h

/-- Regroup the tuple sum before substituting the last point of every block. -/
theorem sumSignedCounts {L : Type*} [Fintype L] {r : ℕ}
    (tuple : Fin r → L) (sign : Fin r → ℤ) (point : L → G) :
    (∑ l, signedCount tuple sign l • point l) = ∑ j, sign j • point (tuple j) := by
  classical
  simp only [signedCount, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

/-- The independent coefficients in the signed relation, after expanding
the point in the last slot of every block. -/
theorem expandBlockSum {r : ℕ} (c : BlockLabel B R (r+1) → ℤ)
    (T : G) (free : B → Fin r → G) (reserve : R → G) :
    (∑ l, c l • pointOfLabel T free reserve l) =
      (∑ b, c (.inl (b, Fin.last r))) • T +
        (∑ b, ∑ j, (c (.inl (b, j.castSucc)) - c (.inl (b, Fin.last r))) • free b j) +
        (∑ h, c (.inr h) • reserve h) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_castSucc, pointOfLabel, Fin.lastCases_last, Fin.lastCases_castSucc,
    smul_sub, Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- An integer can be recovered by testing its action on all values of a
free parameter. This applies in the symbolic integer model and for an
elliptic curve over an algebraic closure once nontriviality of `[n]` is known. -/
theorem compareGenericBlockCounts {r : ℕ} (c : BlockLabel B R (r+1) → ℤ) (ε : ℤ)
    (separates : ∀ n : ℤ, (∀ P : G, n • P = 0) → n = 0)
    (relation : ∀ (T : G) (free : B → Fin r → G) (reserve : R → G),
      (∑ l, c l • pointOfLabel T free reserve l) = ε • T) :
    (∑ b, c (.inl (b, Fin.last r))) = ε ∧
      (∀ b j, c (.inl (b, j)) = c (.inl (b, Fin.last r))) ∧
      ∀ h, c (.inr h) = 0 := by
  classical
  have target : (∑ b, c (.inl (b, Fin.last r))) = ε := by
    apply sub_eq_zero.mp
    apply separates
    intro P
    have h := relation P (fun _ _ => 0) (fun _ => 0)
    rw [expandBlockSum] at h
    simp only [smul_zero, Finset.sum_const_zero, add_zero] at h
    simpa only [sub_smul, sub_eq_zero] using h
  have freeEq (b : B) (j : Fin r) :
      c (.inl (b, j.castSucc)) = c (.inl (b, Fin.last r)) := by
    apply sub_eq_zero.mp
    apply separates
    intro P
    have h := relation 0 (fun a i => if a = b then if i = j then P else 0 else 0)
      (fun _ => 0)
    rw [expandBlockSum] at h
    simpa only [smul_zero, Finset.sum_const_zero, add_zero, zero_add, smul_ite,
      Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have reserveEq (a : R) : c (.inr a) = 0 := by
    apply separates
    intro P
    have h := relation 0 (fun _ _ => 0) (fun h => if h = a then P else 0)
    rw [expandBlockSum] at h
    simpa only [smul_zero, Finset.sum_const_zero, zero_add, smul_ite,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  refine ⟨target, ?_, reserveEq⟩
  intro b j
  exact Fin.lastCases rfl (freeEq b) j

/-- Within the test grid of one block, a universally valid signed relation
forces the tuple to be exactly that block in its given order. -/
theorem genericTestTupleUnique {r : ℕ} (b : B)
    (tuple : Fin (r+1) → BlockLabel B R (r+1)) (sign : Fin (r+1) → ℤ)
    (signUnit : ∀ j, (sign j).natAbs = 1) {ε : ℤ} (unit : ε.natAbs = 1)
    (allowed : ∀ j, tuple j = .inl (b, j) ∨ ∃ a, tuple j = .inr a)
    (separates : ∀ n : ℤ, (∀ P : G, n • P = 0) → n = 0)
    (relation : ∀ (T : G) (free : B → Fin r → G) (reserve : R → G),
      (∑ j, sign j • pointOfLabel T free reserve (tuple j)) = ε • T) :
    tuple = fun j => .inl (b, j) := by
  have expanded T free reserve :=
    (sumSignedCounts tuple sign (pointOfLabel T free reserve)).trans (relation T free reserve)
  obtain ⟨target, constant, _⟩ := compareGenericBlockCounts (signedCount tuple sign) ε
    separates expanded
  obtain ⟨h, inside, _⟩ := occurrencesExhaustBlock (Nat.succ_pos r) tuple sign signUnit
    (fun a => signedCount tuple sign (.inl (a, Fin.last r))) unit target constant
  funext j
  rcases allowed j with current | ⟨a, outside⟩
  · exact current
  · obtain ⟨k, hk⟩ := inside j
    rw [hk] at outside
    cases outside

omit [Fintype B] [Fintype R] in
/-- The designated tuple itself is a solution of the symbolic fixed-sum
equation. -/
theorem designatedBlockSumsToTarget {r : ℕ} (b : B)
    (T : G) (free : B → Fin r → G) (reserve : R → G) :
    (∑ j : Fin (r+1), pointOfLabel T free reserve (.inl (b, j))) = T := by
  rw [Fin.sum_univ_castSucc]
  simp only [pointOfLabel, Fin.lastCases_castSucc, Fin.lastCases_last]
  abel

end GenericBlock

section ClearedMatrix

variable {F I J : Type*} [CommRing F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Each source factor in the row multiplier is retained except the one
corresponding to the current summand. The representation permits repeated
source polynomials for different ordered tuples. -/
def clearedReadout (source weights : I → J → F) (rows : I → J → I → F) : Matrix I I F :=
  fun i k => ∑ j, (weights i j * ∏ j' ∈ Finset.univ.erase j, source i j') * rows i j k

/-- A coefficient specialization acts directly on each cleared grid term. -/
theorem clearedReadoutMap {A : Type*} [CommRing A] (specialize : F →+* A)
    (source weights : I → J → F) (rows : I → J → I → F) :
    specialize.mapMatrix (clearedReadout source weights rows) =
      clearedReadout (fun i j => specialize (source i j))
        (fun i j => specialize (weights i j)) (fun i j k => specialize (rows i j k)) := by
  ext i k
  simp [clearedReadout, map_sum, map_prod]

/-- On a grid with exactly one source zero, the cleared row is a nonzero
multiple of the evaluation row of that tuple. -/
theorem clearedReadoutAtUniqueZeros [IsDomain F] (source weights : I → J → F) (rows : I → J → I → F)
    (chosen : I → J) (zero : ∀ i, source i (chosen i) = 0)
    (others : ∀ i j, j ≠ chosen i → source i j ≠ 0)
    (weightNeZero : ∀ i, weights i (chosen i) ≠ 0) :
    ∃ scale : I → F, (∀ i, scale i ≠ 0) ∧
      clearedReadout source weights rows =
        Matrix.diagonal scale * Matrix.of (fun i k => rows i (chosen i) k) := by
  let scale (i : I) := weights i (chosen i) * ∏ j ∈ Finset.univ.erase (chosen i), source i j
  refine ⟨scale, ?_, ?_⟩
  · intro i
    exact mul_ne_zero (weightNeZero i)
      (Finset.prod_ne_zero_iff.mpr fun j hj => others i j (Finset.mem_erase.mp hj).1)
  · ext i k
    rw [Matrix.diagonal_mul, clearedReadout, Matrix.of_apply]
    rw [Finset.sum_eq_single (chosen i)]
    · intro j _ off
      have term : ∏ j' ∈ Finset.univ.erase j, source i j' = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm off, Finset.mem_univ _⟩) (zero i)
      simp [term]
    · simp

theorem clearedReadoutDetNeZero [IsDomain F] (source weights : I → J → F) (rows : I → J → I → F)
    (chosen : I → J) (zero : ∀ i, source i (chosen i) = 0)
    (others : ∀ i j, j ≠ chosen i → source i j ≠ 0)
    (weightNeZero : ∀ i, weights i (chosen i) ≠ 0)
    (evaluationDet : (Matrix.of fun i k => rows i (chosen i) k).det ≠ 0) :
    (clearedReadout source weights rows).det ≠ 0 := by
  obtain ⟨scale, nonzero, shape⟩ :=
    clearedReadoutAtUniqueZeros source weights rows chosen zero others weightNeZero
  rw [shape, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => nonzero i) evaluationDet

/-- Pull nonvanishing back from the specialized cleared readout to the
original parameter ring, which may be a multivariate polynomial ring. -/
theorem clearedReadoutNonzeroOfSpecialization {A : Type*} [CommRing A] [IsDomain A]
    (specialize : F →+* A) (source weights : I → J → F) (rows : I → J → I → F)
    (chosen : I → J) (zero : ∀ i, specialize (source i (chosen i)) = 0)
    (others : ∀ i j, j ≠ chosen i → specialize (source i j) ≠ 0)
    (weightNeZero : ∀ i, specialize (weights i (chosen i)) ≠ 0)
    (evaluationDet : (Matrix.of fun i k => specialize (rows i (chosen i) k)).det ≠ 0) :
    (clearedReadout source weights rows).det ≠ 0 := by
  intro h
  have hn := clearedReadoutDetNeZero (fun i j => specialize (source i j))
    (fun i j => specialize (weights i j)) (fun i j k => specialize (rows i j k))
    chosen zero others weightNeZero evaluationDet
  rw [← clearedReadoutMap, ← specialize.map_det, h, map_zero] at hn
  exact hn rfl

end ClearedMatrix

section DifferenceProducts

variable {F J : Type*} [CommRing F] [Fintype J] [DecidableEq J]

/-- The denominator of the top Lagrange read at a node. -/
def lagrangeDenominator (z : J → F) (j : J) : F :=
  ∏ k ∈ Finset.univ.erase j, (z j - z k)

/-- The product over ordered differences is the ordinary Vandermonde
squared, up to sign. Omitting the selected node's factor gives an exact
polynomial denominator clearing factor. -/
theorem lagrangeDenominatorDividesOrderedDifferences (z : J → F) (j : J) :
    lagrangeDenominator z j ∣ ∏ k, lagrangeDenominator z k := by
  refine ⟨∏ k ∈ Finset.univ.erase j, lagrangeDenominator z k, ?_⟩
  rw [mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

theorem lagrangeDenominatorNonzero [IsDomain F] {z : J → F} (distinct : Function.Injective z)
    (j : J) : lagrangeDenominator z j ≠ 0 := by
  unfold lagrangeDenominator
  exact Finset.prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr fun equal => (Finset.mem_erase.mp hk).1 (distinct equal).symm

end DifferenceProducts

section EvaluationRank

variable {F X : Type*} [Field F]

/-- If no nonzero coefficient vector is annihilated by all candidate rows,
the rows contain a square evaluation matrix with nonzero determinant. -/
theorem existsInvertibleEvaluation {n : ℕ} (row : X → Fin n → F)
    (noCommonKernel : ∀ c : Fin n → F, (∀ x, ∑ i, row x i * c i = 0) → c = 0) :
    ∃ choose : Fin n → X, (Matrix.of fun i j => row (choose i) j).det ≠ 0 := by
  classical
  let W := Submodule.span F (Set.range row)
  have spanTop : W = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply bot_unique
    intro φ member
    let c : Fin n → F := fun i => φ (Pi.single i 1)
    have expansion (v : Fin n → F) : φ v = ∑ i, v i * c i := by
      have sumSingle : (∑ i, v i • Pi.single i (1 : F)) = v := by
        ext j
        simp [Pi.single_apply, Finset.sum_ite_eq]
      calc
        φ v = φ (∑ i, v i • Pi.single i (1 : F)) := congrArg φ sumSingle.symm
        _ = ∑ i, v i * c i := by simp [c, smul_eq_mul]
    have vanishes (x : X) : ∑ i, row x i * c i = 0 := by
      rw [← expansion]
      exact (Submodule.mem_dualAnnihilator φ).mp member _ (Submodule.subset_span ⟨x, rfl⟩)
    have coeffZero := noCommonKernel c vanishes
    apply (Submodule.mem_bot F).mpr
    apply LinearMap.ext
    intro v
    change φ v = 0
    rw [expansion, coeffZero]
    simp
  have dimension : Module.finrank F W = n := by
    rw [spanTop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨select, inRange, _, indep⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range row)
  let selected : Fin n → (Fin n → F) := select ∘ (finCongr dimension).symm
  have each (i : Fin n) : ∃ x, row x = selected i := inRange ((finCongr dimension).symm i)
  choose choose spec using each
  let M : Matrix (Fin n) (Fin n) F := fun i j => row (choose i) j
  have rowEq : M.row = selected := by funext i; exact spec i
  have independent : LinearIndependent F M.row := by
    rw [rowEq]
    exact indep.comp _ (finCongr dimension).symm.injective
  exact ⟨choose, Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_row independent)⟩

end EvaluationRank

section ExtendRank

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A new row whose entries are K-linearly independent raises the rank over
an extension field if the old rows already have an invertible minor. This
applies at one step in a tower of successive Laurent extensions. -/
theorem prependIndependentEvaluationRow {n : ℕ}
    (old : Matrix (Fin n) (Fin (n+1)) K) (row : Fin (n+1) → L)
    (previous : (old.submatrix id Fin.succ).det ≠ 0) (independent : LinearIndependent K row) :
    (Matrix.of (Fin.cons row (fun i j => algebraMap K L (old i j)))).det ≠ 0 := by
  classical
  let M : Matrix (Fin (n+1)) (Fin (n+1)) L :=
    Matrix.of (Fin.cons row (fun i j => algebraMap K L (old i j)))
  let coefficient (j : Fin (n+1)) : K := (-1)^j.val * (old.submatrix id j.succAbove).det
  have atZero : coefficient 0 ≠ 0 := by simpa [coefficient] using previous
  have expansion : M.det = ∑ j, coefficient j • row j := by
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    have tail : M.submatrix Fin.succ j.succAbove =
        (algebraMap K L).mapMatrix (old.submatrix id j.succAbove) := by
      ext i k
      simp [M]
    rw [tail, ← (algebraMap K L).map_det]
    simp only [M, Matrix.of_apply, Fin.cons_zero, coefficient, Algebra.smul_def, map_mul,
      map_pow, map_neg, map_one]
    ac_rfl
  intro h
  change M.det = 0 at h
  rw [expansion] at h
  exact atZero ((Fintype.linearIndependent_iff.mp independent) coefficient h 0)

end ExtendRank

section PoleDominance

variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ]

open Polynomial

/-- A polynomial with coefficients in the constant field is regular at any
place where its argument is regular. -/
theorem valuationAevalLeOne (v : Valuation L Γ) [v.IsTrivialOn K]
    (a : K[X]) {x : L} (regular : v x ≤ 1) : v (a.aeval x) ≤ 1 := by
  nth_rw 1 [Polynomial.as_sum_range a]
  rw [map_sum]
  apply v.map_sum_le
  intro i _
  have coeffBound : v (algebraMap K L (a.coeff i)) ≤ 1 := by
    by_cases hz : a.coeff i = 0
    · simp [hz]
    · rw [Valuation.IsTrivialOn.eq_one _ hz]
  rw [Polynomial.aeval_monomial, map_mul, map_pow]
  calc
    v (algebraMap K L (a.coeff i)) * v x ^ i ≤ 1 * v x ^ i :=
      mul_le_mul_of_nonneg_right coeffBound zero_le
    _ ≤ 1 := by simpa using (pow_le_one₀ (n := i) zero_le regular)

/-- The unique pole in a block of abscissa functions witnesses a nonzero
value of the row functional for every nonzero polynomial. -/
theorem blockPolynomialSumNeZero {r : ℕ} (v : Valuation L Γ) [v.IsTrivialOn K]
    (x : Fin r → L) (i : Fin r) (pole : 1 < v (x i))
    (regular : ∀ j, j ≠ i → v (x j) ≤ 1) (cardNeZero : (r : L) ≠ 0)
    {a : K[X]} (nonzero : a ≠ 0) : (∑ j, a.aeval (x j)) ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos a.natDegree with constant | nonconstant
  · have cNeZero : a.coeff 0 ≠ 0 := by
      intro hc
      apply nonzero
      rw [Polynomial.eq_C_of_natDegree_eq_zero constant, hc, map_zero]
    rw [Polynomial.eq_C_of_natDegree_eq_zero constant]
    simpa [nsmul_eq_mul] using mul_ne_zero cardNeZero
      ((_root_.map_ne_zero (algebraMap K L)).mpr cNeZero)
  · have main : 1 < v (a.aeval (x i)) := by
      rw [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ pole nonzero]
      simpa using pow_lt_pow_right₀ pole nonconstant
    have same : v (∑ j, a.aeval (x j)) = v (a.aeval (x i)) := by
      apply v.map_sum_eq_of_lt (Finset.mem_univ i)
      intro j mem
      have different : j ≠ i := by simpa using (Finset.mem_sdiff.mp mem).2
      exact (valuationAevalLeOne v a (regular j different)).trans_lt main
    intro zero
    rw [zero, map_zero] at same
    exact (ne_of_gt (zero_le_one.trans_lt main)) same.symm

/-- With one pole and all other abscissas regular, the block power sums
are linearly independent over the constant field. -/
theorem blockPowerSumsIndependent {r n : ℕ} (v : Valuation L Γ) [v.IsTrivialOn K]
    (x : Fin r → L) (i : Fin r) (pole : 1 < v (x i))
    (regular : ∀ j, j ≠ i → v (x j) ≤ 1) (cardNeZero : (r : L) ≠ 0) :
    LinearIndependent K (fun k : Fin n => ∑ j, x j ^ k.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h
  let a : K[X] := ∑ k : Fin n, Polynomial.monomial k.val (c k)
  have aZero : a = 0 := by
    by_contra! hne
    apply blockPolynomialSumNeZero (K := K) v x i pole regular cardNeZero hne
    simp only [a, map_sum, Polynomial.aeval_monomial]
    rw [Finset.sum_comm]
    simpa only [Algebra.smul_def, Finset.mul_sum] using h
  intro k
  have coeff : a.coeff k.val = c k := by
    change (∑ i : Fin n, Polynomial.monomial i.val (c i)).coeff k.val = c k
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · exact Polynomial.coeff_monomial_same _ _
    · intro l _ different
      exact Polynomial.coeff_monomial_of_ne _ (fun equal => different (Fin.ext equal.symm))
    · simp
  simpa [aZero] using coeff.symm

end PoleDominance

section Translation

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]

/-- If the moving point approaches infinity, the explicit addition formula
for its difference with a regular affine point has a regular abscissa.
Both curve equations are used to cancel the leading cubic terms. -/
theorem shortWeierstrassTranslatedAbscissaRegular (v : Valuation L Γ)
    {A B x y u w : L} (moving : y^2 = x^3+A*x+B) (fixed : w^2 = u^3+A*u+B)
    (pole : 1 < v x) (aBound : v A ≤ 1) (bBound : v B ≤ 1)
    (uBound : v u ≤ 1) (wBound : v w ≤ 1) :
    v (((y+w)/(x-u))^2-x-u) ≤ 1 := by
  have xSquare : 1 < v x ^ 2 := by
    simpa using (pow_lt_pow_right₀ pole (show 0 < 2 by decide))
  have xLeSquare : v x ≤ v x ^ 2 := by
    simpa using (pow_le_pow_right₀ pole.le (show 1 ≤ 2 by decide))
  have xLeCube : v x ≤ v x ^ 3 := by
    simpa using (pow_le_pow_right₀ pole.le (show 1 ≤ 3 by decide))
  have aTimesX : v (A*x) ≤ v x := by
    rw [map_mul]
    simpa using (mul_le_mul_of_nonneg_right aBound (show 0 ≤ v x from zero_le))
  have ySquared : v y ^ 2 ≤ v x ^ 3 := by
    rw [← map_pow, moving]
    refine v.map_add_le (v.map_add_le ?_ (aTimesX.trans xLeCube)) ?_
    · rw [map_pow]
    · exact bBound.trans (pole.le.trans xLeCube)
  have yBound : v y ≤ v x ^ 2 := by
    by_contra! greater
    have bad := pow_lt_pow_left₀ greater (show 0 ≤ v x ^ 2 from zero_le)
      (show 2 ≠ 0 by decide)
    rw [← pow_mul] at bad
    exact (not_lt_of_ge ySquared) ((pow_lt_pow_right₀ pole (show 3 < 2*2 by decide)).trans bad)
  have denominator : v (x-u) = v x := v.map_sub_eq_of_lt_left (uBound.trans_lt pole)
  have xNeU : x-u ≠ 0 := (_root_.map_ne_zero v).mp (denominator ▸ (ne_of_gt (zero_le_one.trans_lt pole)))
  have identity : ((y+w)/(x-u))^2-x-u =
      (u*x^2+(A+u^2)*x+(w+w)*y+(A*u+(B+B)))/(x-u)^2 := by
    field_simp
    linear_combination moving + fixed
  rw [identity, v.map_div, map_pow, denominator, div_le_one₀ (zero_le_one.trans_lt xSquare)]
  have leftMul {m z : L} {d : Γ} (bound : v m ≤ 1) (zBound : v z ≤ d) :
      v (m*z) ≤ d := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right bound (show 0 ≤ v z from zero_le)).trans (by simpa)
  have uSq : v (u^2) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le uBound
  exact v.map_add_le (v.map_add_le (v.map_add_le (leftMul uBound (by rw [map_pow]))
    (leftMul (v.map_add_le aBound uSq) xLeSquare))
    (leftMul (v.map_add_le wBound wBound) yBound))
    ((v.map_add_le (leftMul aBound uBound) (v.map_add_le bBound bBound)).trans xSquare.le)

end Translation

section LaurentPoint

open scoped LaurentSeries PowerSeries

/-- A short Weierstrass equation over a field of odd characteristic has
an explicit Laurent-series point whose abscissa has a pole. Hensel's lemma
supplies the square root of `1 + A t^4 + B t^6` with constant coefficient 1. -/
theorem existsLaurentPolePoint {K : Type*} [Field K] (A B : K) (two : (2 : K) ≠ 0) :
    ∃ x y : K⸨X⸩, y^2 = x^3+(algebraMap K K⸨X⸩ A)*x+(algebraMap K K⸨X⸩ B) ∧
      1 < Valued.v x := by
  let t : K⟦X⟧ := PowerSeries.X
  let radicand : K⟦X⟧ := 1 + PowerSeries.C A * t^4 + PowerSeries.C B * t^6
  let f : Polynomial K⟦X⟧ := Polynomial.X^2 - Polynomial.C radicand
  let I : Ideal K⟦X⟧ := Ideal.span {PowerSeries.X}
  have monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have rootMod : f.eval 1 ∈ I := by
    change f.eval 1 ∈ Ideal.span {PowerSeries.X}
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, radicand, t]
  have derivativeUnit : IsUnit (f.derivative.eval 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have twoConst : PowerSeries.constantCoeff (2 : K⟦X⟧) = 2 :=
      map_ofNat PowerSeries.constantCoeff 2
    simpa [f, Polynomial.derivative_X_pow, isUnit_iff_ne_zero, one_add_one_eq_two, twoConst] using two
  obtain ⟨z, root, _⟩ := HenselianRing.is_henselian f monic 1 rootMod
    (derivativeUnit.map (Ideal.Quotient.mk I))
  have square : z^2 = radicand := by
    simpa [f, Polynomial.IsRoot, sub_eq_zero] using root
  let z' : K⸨X⸩ := algebraMap K⟦X⟧ K⸨X⸩ z
  let t' : K⸨X⸩ := algebraMap K⟦X⟧ K⸨X⸩ t
  have tNeZero : t' ≠ 0 := by
    intro hz
    have h := IsFractionRing.injective K⟦X⟧ K⸨X⸩ (by simpa [t'] using hz :
      algebraMap K⟦X⟧ K⸨X⸩ t = algebraMap K⟦X⟧ K⸨X⸩ 0)
    exact PowerSeries.X_ne_zero h
  have mapSquare : z'^2 = 1 + algebraMap K K⸨X⸩ A * t'^4 + algebraMap K K⸨X⸩ B * t'^6 := by
    rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
    simpa only [z', t', radicand, map_add, map_mul, map_one, map_pow,
      LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C] using
      congrArg (algebraMap K⟦X⟧ K⸨X⸩) square
  refine ⟨(t'^2)⁻¹,z'/(t'^3),?_,?_⟩
  · field_simp
    linear_combination mapSquare
  · rw [map_inv₀]
    have tVal : Valued.v (t'^2) = WithZero.exp (-(2 : ℤ)) := by
      simpa [t', t, LaurentSeries.coe_algebraMap] using LaurentSeries.valuation_X_pow K 2
    rw [tVal, ← WithZero.exp_neg]
    exact WithZero.exp_lt_exp.mpr (by decide : (0 : ℤ) < -(-2))

theorem laurentValuationTrivialOnConstants {K : Type*} [Field K] :
    (Valued.v : Valuation K⸨X⸩ (WithZero (Multiplicative ℤ))).IsTrivialOn K := by
  constructor
  intro a h
  rw [LaurentSeries.algebraMap_apply, ← PowerSeries.coe_C, LaurentSeries.valuation_def]
  rw [← LaurentSeries.coe_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
  change PowerSeries.C a ∉ Ideal.span {PowerSeries.X}
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, PowerSeries.constantCoeff_C]
  exact h

open scoped Classical in
/-- An affine target point splits over the Laurent series into two affine
points, exactly one of which has an abscissa with a pole. -/
theorem existsLaurentSplitOfAffinePoint {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (a1 : W.a₁ = 0) (a2 : W.a₂ = 0) (a3 : W.a₃ = 0) (two : (2 : K) ≠ 0)
    {u w : K} (on : W.Equation u w) :
    let E := W.map (algebraMap K K⸨X⸩)
    ∃ P Q : E.Point, P+Q = .mk (on.map (algebraMap K K⸨X⸩)) ∧
      P.xRep 1 = 1 ∧ Q.xRep 1 = 1 ∧ 1 < Valued.v (P.xRep 0) ∧ Valued.v (Q.xRep 0) ≤ 1 := by
  classical
  dsimp only
  let E := W.map (algebraMap K K⸨X⸩)
  let v : Valuation K⸨X⸩ (WithZero (Multiplicative ℤ)) := Valued.v
  let _ : v.IsTrivialOn K := laurentValuationTrivialOnConstants
  have constantLe (a : K) : v (algebraMap K K⸨X⸩ a) ≤ 1 := by
    by_cases hz : a = 0
    · simp [hz]
    · rw [Valuation.IsTrivialOn.eq_one _ hz]
  have e1 : E.a₁ = 0 := by simp [E, WeierstrassCurve.map, a1]
  have e2 : E.a₂ = 0 := by simp [E, WeierstrassCurve.map, a2]
  have e3 : E.a₃ = 0 := by simp [E, WeierstrassCurve.map, a3]
  obtain ⟨x,y,eq,pole⟩ := existsLaurentPolePoint W.a₄ W.a₆ two
  have moving : E.Equation x y := by
    rwa [WeierstrassCurve.Affine.equation_iff, e1, e2, e3, zero_mul, zero_mul,
      zero_mul, add_zero, add_zero, add_zero]
  let u' := algebraMap K K⸨X⸩ u
  let w' := algebraMap K K⸨X⸩ w
  have fixed : E.Equation u' w' := on.map _
  have fixedEq : w'^2 = u'^3+(algebraMap K K⸨X⸩ W.a₄)*u'+(algebraMap K K⸨X⸩ W.a₆) := by
    have h := (WeierstrassCurve.Affine.equation_iff ..).mp fixed
    simpa [E, WeierstrassCurve.map, a1, a2, a3] using h
  have notEqual : u' ≠ x := by
    intro h
    have bound := constantLe u
    change v u' ≤ 1 at bound
    rw [h] at bound
    exact (not_lt_of_ge bound) pole
  let P : E.Point := .mk moving
  let T : E.Point := .mk fixed
  let Q := T-P
  have xRepQ : Q.xRep = ![((y+w')/(x-u'))^2-x-u',1] := by
    have formula := WeierstrassCurve.Affine.Point.xRep_sub_of_X_ne
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mp fixed)
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mp moving) notEqual
    simp only [e1, e2, e3, zero_mul, add_zero, zero_add] at formula
    change (T-P).xRep = _
    rw [show T = .some _ _ (WeierstrassCurve.Affine.equation_iff_nonsingular.mp fixed) from rfl,
      show P = .some _ _ (WeierstrassCurve.Affine.equation_iff_nonsingular.mp moving) from rfl,
      formula]
    congr 1
    field_simp [sub_ne_zero.mpr notEqual, sub_ne_zero.mpr (Ne.symm notEqual)]
    ring
  refine ⟨P,Q,?_,by rfl,by simp [xRepQ],pole,?_⟩
  · change P+(T-P) = T
    abel
  · rw [xRepQ]
    exact shortWeierstrassTranslatedAbscissaRegular v eq fixedEq pole
      (constantLe W.a₄) (constantLe W.a₆) (constantLe u) (constantLe w)

open scoped Classical in
/-- Prescribe the other affine points of a block and split the affine
remainder of its target into two points. The actual fixed-sum block then
has linearly independent power-sum functions over the constant field. -/
theorem existsLaurentBlockWithIndependentPowerSums {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] {m n : ℕ}
    (a1 : W.a₁ = 0) (a2 : W.a₂ = 0) (a3 : W.a₃ = 0) (two : (2 : K) ≠ 0)
    {u w : K} (on : W.Equation u w)
    (middle : Fin m → (W.map (algebraMap K K⸨X⸩)).Point)
    (middleAffine : ∀ j, (middle j).xRep 1 = 1)
    (middleRegular : ∀ j, Valued.v ((middle j).xRep 0) ≤ 1)
    (cardNeZero : ((m+2 : ℕ) : K⸨X⸩) ≠ 0) :
    let E := W.map (algebraMap K K⸨X⸩)
    letI : Module K K⸨X⸩ := Algebra.toModule
    ∃ pts : Fin (m+2) → E.Point,
      (∑ j, pts j) = .mk (on.map (algebraMap K K⸨X⸩)) + ∑ j, middle j ∧
      (∀ j, (pts j).xRep 1 = 1) ∧
      LinearIndependent K (fun k : Fin n => ∑ j, (pts j).xRep 0 ^ k.val) := by
  classical
  dsimp only
  obtain ⟨P,Q,pair,affP,affQ,pole,regQ⟩ := existsLaurentSplitOfAffinePoint W a1 a2 a3 two on
  let pts : Fin (m+2) → (W.map (algebraMap K K⸨X⸩)).Point := Fin.cons P (Fin.cons Q middle)
  have sumEq : ∑ j, pts j = .mk (on.map (algebraMap K K⸨X⸩)) + ∑ j, middle j := by
    simp only [pts, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← add_assoc, pair]
  have affine (j : Fin (m+2)) : (pts j).xRep 1 = 1 := by
    refine Fin.cases (motive := fun j => (pts j).xRep 1 = 1) ?_ (fun i => ?_) j
    · simpa only [pts, Fin.cons_zero] using affP
    · refine Fin.cases (motive := fun i => (pts i.succ).xRep 1 = 1) ?_ (fun k => ?_) i
      · simpa only [pts, Fin.cons_succ, Fin.cons_zero] using affQ
      · simpa only [pts, Fin.cons_succ] using middleAffine k
  have regular (j : Fin (m+2)) (different : j ≠ 0) : Valued.v ((pts j).xRep 0) ≤ 1 := by
    revert different
    refine Fin.cases (motive := fun j => j ≠ 0 → Valued.v ((pts j).xRep 0) ≤ 1)
      (fun h => (h rfl).elim) (fun i _ => ?_) j
    refine Fin.cases (motive := fun i => Valued.v ((pts i.succ).xRep 0) ≤ 1) ?_ (fun k => ?_) i
    · simpa only [pts, Fin.cons_succ, Fin.cons_zero] using regQ
    · simpa only [pts, Fin.cons_succ] using middleRegular k
  let v : Valuation K⸨X⸩ (WithZero (Multiplicative ℤ)) := Valued.v
  let _ : v.IsTrivialOn K := laurentValuationTrivialOnConstants
  let _ : Module K K⸨X⸩ := Algebra.toModule
  have poleAt : 1 < v ((pts 0).xRep 0) := by
    simpa only [pts, Fin.cons_zero] using pole
  have independent : LinearIndependent K (fun k : Fin n => ∑ j, (pts j).xRep 0 ^ k.val) :=
    blockPowerSumsIndependent (K := K) (L := K⸨X⸩) (r := m+2) (n := n)
      v (fun i => (pts i).xRep 0) 0 poleAt regular cardNeZero
  exact ⟨pts,sumEq,affine,independent⟩

open scoped Classical in
/-- One concrete step of extending the evaluation rank through a Laurent
field extension, with a new block of actual affine elliptic points. -/
theorem extendEvaluationByLaurentBlock {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] {m n : ℕ}
    (a1 : W.a₁ = 0) (a2 : W.a₂ = 0) (a3 : W.a₃ = 0) (two : (2 : K) ≠ 0)
    {u w : K} (on : W.Equation u w)
    (middle : Fin m → (W.map (algebraMap K K⸨X⸩)).Point)
    (middleAffine : ∀ j, (middle j).xRep 1 = 1)
    (middleRegular : ∀ j, Valued.v ((middle j).xRep 0) ≤ 1)
    (cardNeZero : ((m+2 : ℕ) : K⸨X⸩) ≠ 0)
    (old : Matrix (Fin n) (Fin (n+1)) K) (previous : (old.submatrix id Fin.succ).det ≠ 0) :
    let E := W.map (algebraMap K K⸨X⸩)
    ∃ pts : Fin (m+2) → E.Point,
      (∑ j, pts j) = .mk (on.map (algebraMap K K⸨X⸩)) + ∑ j, middle j ∧
      (∀ j, (pts j).xRep 1 = 1) ∧
      (Matrix.of (Fin.cons (fun k : Fin (n+1) => ∑ j, (pts j).xRep 0 ^ k.val)
        (fun i k => algebraMap K K⸨X⸩ (old i k)))).det ≠ 0 := by
  classical
  dsimp only
  obtain ⟨pts,sumEq,affine,independent⟩ :=
    existsLaurentBlockWithIndependentPowerSums (n := n+1) W a1 a2 a3 two on
      middle middleAffine middleRegular cardNeZero
  refine ⟨pts,sumEq,affine,?_⟩
  exact prependIndependentEvaluationRow (K := K) (L := K⸨X⸩) old _ previous independent

end LaurentPoint

end SemaevLastFall
