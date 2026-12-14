module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The recursive Semaev source

The Sylvester matrix uses prescribed degrees so that specialization
keeps the whole projective zero set, including infinity.
-/

@[expose] public section

namespace SemaevLastFall

open Polynomial

/-- A projective root of the degree-bounded binary form represented by
an affine univariate polynomial. The option value none denotes infinity. -/
def projectiveRoot {K : Type*} [Semiring K] (f : K[X]) (degree : ℕ) : Option K → Prop
  | none => f.coeff degree = 0
  | some x => f.IsRoot x

section Resultant

variable {K : Type*} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem natDegreeLtOfPaddedTopZero (f : K[X]) (m : ℕ)
    (pos : 0 < m) (fits : f.natDegree ≤ m) (topZero : f.coeff m = 0) :
    f.natDegree < m := by
  by_contra! alt
  have eq := le_antisymm fits alt
  have zero := Polynomial.leadingCoeff_eq_zero.mp (by simpa [← eq] using topZero)
  rw [zero, natDegree_zero] at eq
  omega

private theorem resultantZeroIffFiniteOfTopNeZero (f g : K[X]) (m n : ℕ)
    (fm : f.natDegree ≤ m) (gn : g.natDegree ≤ n) (top : f.coeff m ≠ 0) :
    f.resultant g m n = 0 ↔ ∃ x, f.IsRoot x ∧ g.IsRoot x := by
  have nonzero : f ≠ 0 := by
    intro h
    exact top (by simp [h])
  have exactDegree : f.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero fm top
  rw [← exactDegree, resultant_eq_prod_eval _ _ _ gn (IsAlgClosed.splits f),
    mul_eq_zero, or_iff_right (pow_ne_zero _ (leadingCoeff_ne_zero.mpr nonzero)),
    Multiset.prod_eq_zero_iff, Multiset.mem_map]
  simp only [mem_roots nonzero, Polynomial.IsRoot.def]

/-- A fixed-size resultant vanishes precisely at a common root in the
projective line. If either top coefficient survives, this is the ordinary
finite-root test. If both vanish, the common root is at infinity. -/
theorem resultantZeroIffProjectiveRoot (f g : K[X]) (m n : ℕ)
    (mPos : 0 < m) (nPos : 0 < n) (fm : f.natDegree ≤ m) (gn : g.natDegree ≤ n) :
    f.resultant g m n = 0 ↔ ∃ x : Option K, projectiveRoot f m x ∧ projectiveRoot g n x := by
  have finish {f g : K[X]} {m n : ℕ} (top : f.coeff m ≠ 0) :
      (∃ x, f.IsRoot x ∧ g.IsRoot x) ↔
        ∃ x : Option K, projectiveRoot f m x ∧ projectiveRoot g n x := by
    constructor
    · rintro ⟨x, h⟩
      exact ⟨some x, h⟩
    · rintro ⟨(_ | x), hx⟩
      · exact (top hx.1).elim
      · exact ⟨x, hx⟩
  by_cases fZero : f.coeff m = 0
  · by_cases gZero : g.coeff n = 0
    · have zero := resultant_eq_zero_of_lt_lt f g m n
        (natDegreeLtOfPaddedTopZero f m mPos fm fZero)
        (natDegreeLtOfPaddedTopZero g n nPos gn gZero)
      exact ⟨fun _ => ⟨none, fZero, gZero⟩, fun _ => zero⟩
    · rw [resultant_comm, mul_eq_zero,
        or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
      rw [resultantZeroIffFiniteOfTopNeZero g f n m gn fm gZero, finish (n := m) gZero]
      simp_rw [and_comm]
  · exact (resultantZeroIffFiniteOfTopNeZero f g m n fm gn fZero).trans (finish fZero)

end Resultant

section TopResultant

variable {R I : Type*} [CommRing R]

private theorem coeffProdAtBound (s : Finset I) (p : I → R[X]) (d : I → ℕ)
    (fits : ∀ j ∈ s, (p j).natDegree ≤ d j) :
    (∏ j ∈ s, p j).coeff (∑ j ∈ s, d j) = ∏ j ∈ s, (p j).coeff (d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s outside ih =>
    rw [Finset.prod_insert outside, Finset.sum_insert outside, Finset.prod_insert outside]
    have rest : (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, d i :=
      (natDegree_prod_le s p).trans (Finset.sum_le_sum fun i hi => fits i (Finset.mem_insert_of_mem hi))
    rw [coeff_mul_add_eq_of_natDegree_le (fits j (Finset.mem_insert_self _ _)) rest,
      ih (fun i hi => fits i (Finset.mem_insert_of_mem hi))]

/-- With a separate bound on each column, the coefficient at the sum of
the bounds is the determinant of the bounded top coefficients. -/
theorem determinantTopOfColumnBounds [Fintype I] [DecidableEq I]
    (A : Matrix I I R[X]) (d : I → ℕ) (fits : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ ∑ j, d j ∧
      A.det.coeff (∑ j, d j) = (Matrix.of fun i j => (A i j).coeff (d j)).det := by
  constructor
  · rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    exact (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun j _ => fits (σ j) j))
  · rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro σ _
    calc
      _ = Equiv.Perm.sign σ • (∏ i, A (σ i) i).coeff (∑ j, d j) :=
        AddMonoidAlgebra.coeff_smul_apply _ _ _
      _ = _ := congrArg (fun c : R => Equiv.Perm.sign σ • c)
        (coeffProdAtBound _ _ d (fun j _ => fits (σ j) j))

/-- The Sylvester determinant has exactly the prescribed number of
columns from each input. Top coefficient extraction can therefore be
performed on the input coefficients before taking the resultant. -/
theorem resultantTopOfCoefficientBounds (f g : R[X][X]) (fTop gTop : R[X])
    (m n a b : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ a) (hg : ∀ i, (g.coeff i).natDegree ≤ b)
    (tf : ∀ i, fTop.coeff i = (f.coeff i).coeff a)
    (tg : ∀ i, gTop.coeff i = (g.coeff i).coeff b) :
    (f.resultant g m n).natDegree ≤ m*b+n*a ∧
      (f.resultant g m n).coeff (m*b+n*a) = fTop.resultant gTop m n := by
  classical
  let d : Fin (m+n) → ℕ := Fin.addCases (fun _ => b) (fun _ => a)
  have sum : (∑ j, d j) = m*b+n*a := by
    simp [Fin.sum_univ_add, d]
  have fits (i j : Fin (m+n)) : ((f.sylvester g m n) i j).natDegree ≤ d j := by
    induction j using Fin.addCases
    · simp only [Polynomial.sylvester, Matrix.of_apply, d, Fin.addCases_left]
      split_ifs
      · exact hg _
      · simp
    · simp only [Polynomial.sylvester, Matrix.of_apply, d, Fin.addCases_right]
      split_ifs
      · exact hf _
      · simp
  have matrix : (Matrix.of fun i j => ((f.sylvester g m n) i j).coeff (d j)) =
      fTop.sylvester gTop m n := by
    ext i j
    induction j using Fin.addCases
    · simp only [Polynomial.sylvester, Matrix.of_apply, d, Fin.addCases_left]
      split_ifs <;> simp [tg]
    · simp only [Polynomial.sylvester, Matrix.of_apply, d, Fin.addCases_right]
      split_ifs <;> simp [tf]
  have result := determinantTopOfColumnBounds _ d fits
  rw [sum, matrix] at result
  exact result

/-- When the top quadratic at a removed last slot is a squared linear
factor, the leading resultant coefficient is the indicated evaluation
of the other source slice, squared. -/
theorem resultantTopOfSquaredLinear (f g : R[X][X]) (fTop : R[X]) (m : ℕ) (x : R)
    (hf : ∀ i, (f.coeff i).natDegree ≤ 0) (hg : ∀ i, (g.coeff i).natDegree ≤ 2)
    (tf : ∀ i, fTop.coeff i = (f.coeff i).coeff 0)
    (tg : ∀ i, ((X-C x)^2).coeff i = (g.coeff i).coeff 2)
    (bound : fTop.natDegree ≤ m) :
    (f.resultant g m 2).coeff (m*2) = (fTop.eval x)^2 := by
  have h := (resultantTopOfCoefficientBounds f g fTop ((X-C x)^2) m 2 0 2 hf hg tf tg).2
  simp only [mul_zero, add_zero] at h
  rw [h, resultant_X_sub_C_pow_right _ _ _ _ bound, Nat.mul_comm m 2, pow_mul]
  simp

end TopResultant

section Ternary

open WeierstrassCurve

variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}

/-- The abscissa of an affine point, with the identity sent to infinity. -/
def pointAbscissa : W.Point → Option K
  | .zero => none
  | .some x _ _ => some x

/-- The determinant of the two projective abscissa vectors. -/
noncomputable def xBracket (P Q : W.Point) : K :=
  P.xRep 0 * Q.xRep 1 - P.xRep 1 * Q.xRep 0

theorem xBracketZeroIff (P Q : W.Point) : xBracket P Q = 0 ↔ P = Q ∨ P = -Q := by
  cases P <;> cases Q
  · simp [xBracket, ← Affine.Point.zero_def]
  · simp [xBracket, Affine.Point.xRep, ← Affine.Point.zero_def]
  · simp [xBracket, Affine.Point.xRep, ← Affine.Point.zero_def]
  · simpa only [xBracket, Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, one_mul, sub_eq_zero] using Affine.Point.X_eq_iff

/-- The ternary summation form in the third variable, using the normalized
quadratic coefficient vector of Mathlib's addition–subtraction map. -/
noncomputable def ternarySlice (P Q : W.Point) : K[X] :=
  let c : Fin 3 → K := fun i => (MvPolynomial.eval (P.sym2x Q)) (addSubMap W i)
  C (c 2) * X^2 - C (c 1) * X + C (c 0)

/-- The affine specialization agrees coefficient by coefficient with the
standard normalized third summation polynomial. -/
theorem ternarySliceAffine {a b c d : K} (p : W.Nonsingular a b) (q : W.Nonsingular c d) :
    ternarySlice (.some a b p) (.some c d q) =
      C ((a-c)^2)*X^2 -
        C (2*(a+c)*(a*c)+W.b₂*(a*c)+W.b₄*(a+c)+W.b₆)*X +
        C ((a*c)^2-W.b₄*(a*c)-W.b₆*(a+c)-W.b₈) := by
  let v : Fin 3 → K := fun i =>
    (MvPolynomial.eval ((Affine.Point.some a b p).sym2x (.some c d q))) (addSubMap W i)
  have formula : v = _ := Affine.Point.addSubMap_sym2x_some_some p q
  change C (v 2)*X^2 - C (v 1)*X + C (v 0) = _
  rw [formula]
  rfl

theorem ternarySliceDegreeLe (P Q : W.Point) : (ternarySlice P Q).natDegree ≤ 2 := by
  unfold ternarySlice
  dsimp only
  refine (natDegree_add_le_of_le (m := 2) (n := 2) ?_ ?_).trans (by simp)
  · refine (natDegree_sub_le_of_le (m := 2) (n := 1) ?_ ?_).trans (by decide)
    · exact natDegree_C_mul_X_pow_le _ _
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le (R := K) _ 1
  · simp

/-- A ternary slice with an infinite first input is the square of the
linear factor for the second input. -/
theorem ternarySliceInfinityAffine {x y : K} (h : W.Nonsingular x y) :
    ternarySlice (0 : W.Point) (.some x y h) = (X-C x)^2 := by
  have two : (C (2 : K) : K[X]) = 2 := map_ofNat C 2
  simp [ternarySlice, addSubMap, two]
  ring

/-- Both fixed inputs at infinity give the constant affine polynomial.
Its root in the degree-two binary form is at infinity. -/
theorem ternarySliceInfinityInfinity :
    ternarySlice (0 : W.Point) 0 = 1 := by
  simp [ternarySlice, addSubMap]

theorem ternarySliceComm (P Q : W.Point) : ternarySlice P Q = ternarySlice Q P := by
  unfold ternarySlice
  rw [Affine.Point.sym2x_comm]

private theorem ternaryRootIffQuadraticZero (P Q R : W.Point) :
    projectiveRoot (ternarySlice P Q) 2 (pointAbscissa R) ↔
      (let c : Fin 3 → K := fun i => (MvPolynomial.eval (P.sym2x Q)) (addSubMap W i)
       c 2 * R.xRep 0 ^ 2 - c 1 * R.xRep 0 * R.xRep 1 + c 0 * R.xRep 1 ^ 2) = 0 := by
  cases R
  · simp [pointAbscissa, projectiveRoot, ternarySlice, Affine.Point.xRep]
  · simp [pointAbscissa, projectiveRoot, ternarySlice, Polynomial.IsRoot.def, Affine.Point.xRep]

/-- The ternary form vanishes precisely at the two abscissas of the sum
and the difference. This includes identity points, repeated abscissas,
and torsion points. -/
theorem ternaryRootIffAddSub [DecidableEq K] (P Q R : W.Point) :
    projectiveRoot (ternarySlice P Q) 2 (pointAbscissa R) ↔
      xBracket (P+Q) R = 0 ∨ xBracket (P-Q) R = 0 := by
  obtain ⟨scale, nonzero, factor⟩ :=
    Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  rw [ternaryRootIffQuadraticZero]
  change (scale • (P+Q).sym2x (P-Q)) = _ at factor
  rw [← factor]
  have identity :
      (scale • (P+Q).sym2x (P-Q)) 2 * R.xRep 0 ^ 2 -
        (scale • (P+Q).sym2x (P-Q)) 1 * R.xRep 0 * R.xRep 1 +
        (scale • (P+Q).sym2x (P-Q)) 0 * R.xRep 1 ^ 2 =
      scale * (xBracket (P+Q) R * xBracket (P-Q) R) := by
    have s0 : (P+Q).sym2x (P-Q) 0 = (P+Q).xRep 0 * (P-Q).xRep 0 := by
      rw [Affine.Point.sym2x_eq]
      rfl
    have s1 : (P+Q).sym2x (P-Q) 1 =
        (P+Q).xRep 0 * (P-Q).xRep 1 + (P+Q).xRep 1 * (P-Q).xRep 0 := by
      rw [Affine.Point.sym2x_eq]
      rfl
    have s2 : (P+Q).sym2x (P-Q) 2 = (P+Q).xRep 1 * (P-Q).xRep 1 := by
      rw [Affine.Point.sym2x_eq]
      rfl
    simp only [Pi.smul_apply, smul_eq_mul, s0, s1, s2, xBracket]
    ring
  rw [identity, mul_eq_zero, or_iff_right nonzero, mul_eq_zero]

end Ternary

section Gluing

open WeierstrassCurve

variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}

@[simp] theorem pointAbscissaNeg (P : W.Point) : pointAbscissa (-P) = pointAbscissa P := by
  cases P <;> rfl

theorem pointAbscissaEqIff (P Q : W.Point) :
    pointAbscissa P = pointAbscissa Q ↔ P = Q ∨ P = -Q := by
  rw [← xBracketZeroIff]
  cases P <;> cases Q <;>
    simp [pointAbscissa, xBracket, Affine.Point.xRep, sub_eq_zero]

theorem xBracketZeroIffAbscissa (P Q : W.Point) :
    xBracket P Q = 0 ↔ pointAbscissa P = pointAbscissa Q :=
  (xBracketZeroIff P Q).trans (pointAbscissaEqIff P Q).symm

variable [DecidableEq K]

/-- An abscissa tuple admits a zero-sum choice of its elliptic lifts. -/
def signedSumZero {r : ℕ} (xs : Fin r → Option K) : Prop :=
  ∃ P : Fin r → W.Point, (∀ j, pointAbscissa (P j) = xs j) ∧ ∑ j, P j = 0

theorem signedSumZeroSnoc {r : ℕ} (xs : Fin r → Option K) (last : Option K) :
    signedSumZero (W := W) (Fin.snoc xs last) ↔
      ∃ P : Fin r → W.Point, (∀ j, pointAbscissa (P j) = xs j) ∧
        pointAbscissa (-(∑ j, P j)) = last := by
  constructor
  · rintro ⟨P, lift, zero⟩
    have lastEq : P (Fin.last r) = -(∑ j : Fin r, P j.castSucc) := by
      have sum := (Fin.sum_univ_castSucc P).symm.trans zero
      exact eq_neg_of_add_eq_zero_right sum
    refine ⟨fun j => P j.castSucc, fun j => ?_, ?_⟩
    · simpa only [Fin.snoc_castSucc] using lift j.castSucc
    · simpa only [lastEq, Fin.snoc_last] using lift (Fin.last r)
  · rintro ⟨P, lift, lastLift⟩
    refine ⟨Fin.snoc P (-(∑ j, P j)), ?_, ?_⟩
    · intro j
      refine Fin.lastCases (motive := fun j => pointAbscissa
        (Fin.snoc (α := fun _ => W.Point) P (-(∑ j, P j)) j) =
          Fin.snoc (α := fun _ => Option K) xs last j) ?_ (fun i => ?_) j
      · simpa only [Fin.snoc_last] using lastLift
      · simpa only [Fin.snoc_castSucc] using lift i
    · simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc, add_neg_cancel]

/-- Glue two zero-sum tuples along a common projective abscissa. If their
intermediate lifts agree, negate the whole second tuple to make them cancel. -/
theorem signedSumZeroAppend {m n : ℕ} (xs : Fin m → Option K) (ys : Fin n → Option K) :
    signedSumZero (W := W) (Fin.append xs ys) ↔
      ∃ z, signedSumZero (W := W) (Fin.snoc xs z) ∧
        signedSumZero (W := W) (Fin.snoc ys z) := by
  constructor
  · rintro ⟨P, lift, sumZero⟩
    let A (j : Fin m) := P (Fin.castAdd n j)
    let B (j : Fin n) := P (Fin.natAdd m j)
    have zero : (∑ j, A j) + (∑ j, B j) = 0 := (Fin.sum_univ_add P).symm.trans sumZero
    refine ⟨pointAbscissa (-(∑ j, A j)), (signedSumZeroSnoc xs _).mpr ⟨A, ?_, rfl⟩,
      (signedSumZeroSnoc ys _).mpr ⟨B, ?_, ?_⟩⟩
    · intro j
      simpa only [A, Fin.append_left] using lift (Fin.castAdd n j)
    · intro j
      simpa only [B, Fin.append_right] using lift (Fin.natAdd m j)
    · have h : (∑ j, B j) = -(∑ j, A j) := eq_neg_of_add_eq_zero_right zero
      simp [h]
  · rintro ⟨z, hleft, hright⟩
    obtain ⟨A, liftA, eqA⟩ := (signedSumZeroSnoc xs z).mp hleft
    obtain ⟨B, liftB, eqB⟩ := (signedSumZeroSnoc ys z).mp hright
    have combine (C : Fin n → W.Point) (liftC : ∀ j, pointAbscissa (C j) = ys j)
        (zero : (∑ j, A j) + (∑ j, C j) = 0) :
        signedSumZero (W := W) (Fin.append xs ys) := by
      refine ⟨Fin.append A C, ?_, ?_⟩
      · intro j
        refine Fin.addCases (motive := fun j => pointAbscissa (Fin.append A C j) =
          Fin.append xs ys j) (fun i => ?_) (fun i => ?_) j
        · simpa only [Fin.append_left] using liftA i
        · simpa only [Fin.append_right] using liftC i
      · simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] using zero
    have lifts := (pointAbscissaEqIff (-(∑ j, A j)) (-(∑ j, B j))).mp (eqA.trans eqB.symm)
    rcases lifts with same | opposite
    · apply combine (fun j => -B j)
      · intro j
        simpa only [pointAbscissaNeg] using liftB j
      · rw [Finset.sum_neg_distrib, neg_inj.mp same, add_neg_cancel]
    · apply combine B liftB
      rw [neg_neg] at opposite
      rw [← opposite, add_neg_cancel]

/-- The ternary Semaev slice characterizes a zero-sum lift of its three
projective abscissas. -/
theorem ternaryRootIffSignedSum (P Q R : W.Point) :
    projectiveRoot (ternarySlice P Q) 2 (pointAbscissa R) ↔
      signedSumZero (W := W) (Fin.snoc ![pointAbscissa P, pointAbscissa Q] (pointAbscissa R)) := by
  rw [ternaryRootIffAddSub, xBracketZeroIffAbscissa, xBracketZeroIffAbscissa, signedSumZeroSnoc]
  have hP : ![pointAbscissa P, pointAbscissa Q] (0 : Fin 2) = pointAbscissa P := rfl
  have hQ : ![pointAbscissa P, pointAbscissa Q] (1 : Fin 2) = pointAbscissa Q := rfl
  constructor
  · rintro (sum | diff)
    · refine ⟨![P,Q], ?_, ?_⟩
      · intro i
        fin_cases i <;> rfl
      · rw [Fin.sum_univ_two, pointAbscissaNeg]
        exact sum
    · refine ⟨![P,-Q], ?_, ?_⟩
      · intro i
        fin_cases i
        · rfl
        · exact pointAbscissaNeg Q
      · rw [Fin.sum_univ_two, pointAbscissaNeg]
        have pair : ![P,-Q] (0 : Fin 2) + ![P,-Q] (1 : Fin 2) = P-Q := by
          simp [sub_eq_add_neg]
        rwa [pair]
  · rintro ⟨pts, lift, zero⟩
    have first := (pointAbscissaEqIff (pts 0) P).mp ((lift 0).trans hP)
    have second := (pointAbscissaEqIff (pts 1) Q).mp ((lift 1).trans hQ)
    simp only [Fin.sum_univ_two, pointAbscissaNeg] at zero
    rcases first with hp | hp <;> rcases second with hq | hq <;> rw [hp, hq] at zero
    · exact Or.inl zero
    · exact Or.inr (by simpa only [sub_eq_add_neg] using zero)
    · right
      rw [show -P+Q = -(P-Q) by abel, pointAbscissaNeg] at zero
      exact zero
    · left
      rw [show -P + -Q = -(P+Q) by abel, pointAbscissaNeg] at zero
      exact zero

/-- The exact recursive signed-zero step for a pair of degree-bounded
slices that already characterize their partial zero sums. -/
theorem resultantZeroIffSignedSumAppend [IsAlgClosed K] {m n M N : ℕ}
    (xs : Fin m → Option K) (ys : Fin n → Option K) (f g : K[X])
    (positiveM : 0 < M) (positiveN : 0 < N)
    (fm : f.natDegree ≤ M) (gn : g.natDegree ≤ N)
    (first : ∀ z, projectiveRoot f M z ↔ signedSumZero (W := W) (Fin.snoc xs z))
    (second : ∀ z, projectiveRoot g N z ↔ signedSumZero (W := W) (Fin.snoc ys z)) :
    f.resultant g M N = 0 ↔ signedSumZero (W := W) (Fin.append xs ys) := by
  rw [resultantZeroIffProjectiveRoot f g M N positiveM positiveN fm gn, signedSumZeroAppend]
  simp only [first, second]

end Gluing

end SemaevLastFall
