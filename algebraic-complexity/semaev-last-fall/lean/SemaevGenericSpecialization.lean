module

public import SemaevDeterminant
public import SemaevRecursiveSource
public import SemaevSampling
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# Avoiding exceptional points in the determinant specialization

Nonvanishing at a Laurent-series point of the elliptic curve implies
that a polynomial equation excludes only finitely many affine abscissas.
This lets the pole argument and the signed-sum exclusions hold together
in one specialization.
-/

@[expose] public section

namespace SemaevLastFall

open Polynomial

noncomputable section

section PlanePolynomial

variable {K L : Type*} [Field K] [Field L]

/-- Evaluate the inner polynomial at `x` and the outer polynomial at `y`. -/
def planeEval (f : K →+* L) (x y : L) : K[X][X] →+* L :=
  eval₂RingHom (eval₂RingHom f x) y

private theorem twoTermNormalForm (p : K[X][X]) (degree : p.natDegree < 2) :
    p = C (p.coeff 0) + C (p.coeff 1) * X := by
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' degree]
  simp [Finset.sum_range_succ]

private theorem oddDegreeNormNeZero (c u v : K[X]) (degree : Odd c.natDegree)
    (nonzero : u ≠ 0 ∨ v ≠ 0) : u ^ 2 - c * v ^ 2 ≠ 0 := by
  intro zero
  have cubic : c ≠ 0 := by
    intro h
    simp [h] at degree
  have eq := sub_eq_zero.mp zero
  by_cases vZero : v = 0
  · simp [vZero] at eq
    exact nonzero.elim (fun h => h eq) (fun h => h vZero)
  · have dg := congrArg natDegree eq
    rw [natDegree_pow, natDegree_mul cubic (pow_ne_zero _ vZero), natDegree_pow] at dg
    obtain ⟨k, hk⟩ := degree
    omega

private theorem planeEval_eq_normal (c : K[X]) (g : K[X][X]) (h : K →+* L)
    (x y : L) (on : y ^ 2 = c.eval₂ h x) :
    let remainder := g %ₘ (X ^ 2 - C c)
    planeEval h x y g = (remainder.coeff 0).eval₂ h x + (remainder.coeff 1).eval₂ h x * y := by
  let equation : K[X][X] := X ^ 2 - C c
  let remainder := g %ₘ equation
  change planeEval h x y g = _
  have degree : remainder.natDegree < 2 := by
    have h := natDegree_modByMonic_lt g (monic_X_pow_sub_C c (by decide : 2 ≠ 0))
    have notOne : equation ≠ 1 := by
      intro same
      have impossible := congrArg natDegree same
      simp [equation] at impossible
    simpa [remainder, equation] using h notOne
  have zero : equation.eval₂ (eval₂RingHom h x) y = 0 := by
    simp only [equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, coe_eval₂RingHom, on, sub_self]
  have modEq : planeEval h x y remainder = planeEval h x y g :=
    eval₂_modByMonic_eq_self_of_root zero
  rw [← modEq]
  nth_rw 1 [twoTermNormalForm remainder degree]
  simp [planeEval, remainder, equation]

/-- A plane expression with a nonzero value over any field extension
can vanish along the odd-degree equation `y² = c(x)` at only finitely
many abscissas over the base field. The witness is its quadratic norm. -/
theorem existsAbscissaPolynomial_of_nonzeroPlaneEval (c : K[X]) (oddDegree : Odd c.natDegree)
    (g : K[X][X]) (f : K →+* L) {x₀ y₀ : L}
    (curve : y₀ ^ 2 = c.eval₂ f x₀) (good : planeEval f x₀ y₀ g ≠ 0) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ x y : K, y ^ 2 = c.eval x →
      planeEval (RingHom.id K) x y g = 0 → p.IsRoot x := by
  let remainder := g %ₘ (X ^ 2 - C c)
  let u := remainder.coeff 0
  let v := remainder.coeff 1
  have hne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hg
    have form : planeEval f x₀ y₀ g = u.eval₂ f x₀ + v.eval₂ f x₀ * y₀ :=
      planeEval_eq_normal c g f x₀ y₀ curve
    exact good (by rw [form, hg.1, hg.2]; simp)
  refine ⟨u ^ 2 - c * v ^ 2, oddDegreeNormNeZero c u v oddDegree hne, ?_⟩
  intro x y on zero
  have h : u.eval x + v.eval x * y = 0 := by
    have form : planeEval (RingHom.id K) x y g = u.eval₂ (RingHom.id K) x +
        v.eval₂ (RingHom.id K) x * y :=
      planeEval_eq_normal c g (RingHom.id K) x y (by simpa using on)
    simpa using form.symm.trans zero
  rw [add_eq_zero_iff_eq_neg] at h
  simp only [IsRoot, eval_sub, eval_pow, eval_mul]
  rw [h, neg_sq, mul_pow, on, mul_comm]
  exact sub_self _

end PlanePolynomial

section RankExceptions

open scoped LaurentSeries PowerSeries

variable {K L : Type*} [Field K] [Field L]

private def shortCubic (A B : K) : K[X] := X ^ 3 + C A * X + C B

private theorem shortCubic_natDegree (A B : K) : (shortCubic A B).natDegree = 3 := by
  have linear : (C A * X + C B).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le A _).trans (by simp)
    · simp
  have fits : (C A * X + C B).natDegree < ((X : K[X]) ^ 3).natDegree := by
    simpa using linear.trans_lt (show 1 < 3 by decide)
  rw [shortCubic, add_assoc, natDegree_add_eq_left_of_natDegree_lt fits, natDegree_X_pow]

open scoped Classical in
/-- The chord-and-tangent formula away from the vertical line through
the fixed affine point. -/
private theorem xRep_sub_short_fraction (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (a1 : W.a₁ = 0) (a2 : W.a₂ = 0) (a3 : W.a₃ = 0) {u w x y : K}
    (fixed : W.Equation u w) (moving : W.Equation x y) (distinct : x ≠ u) :
    (WeierstrassCurve.Affine.Point.mk fixed - WeierstrassCurve.Affine.Point.mk moving).xRep =
      ![((w + y) ^ 2 - (u + x) * (x - u) ^ 2) / (x - u) ^ 2, 1] := by
  classical
  have result := WeierstrassCurve.Affine.Point.xRep_sub_of_X_ne
    (W.equation_iff_nonsingular.mp fixed) (W.equation_iff_nonsingular.mp moving) distinct.symm
  simp only [a1, a2, a3, zero_mul, add_zero, zero_add] at result
  rw [show (u - x) ^ 2 = (x - u) ^ 2 by ring] at result
  exact result

/-- The numerator from substituting `x` and `x(T-P)` into `a` and
clearing the square of `x-u` to the power `a.natDegree`. -/
private def rankNumerator (a : K[X]) (u w offset : K) : K[X][X] :=
  let x : K[X][X] := C (X : K[X])
  let y : K[X][X] := X
  let d := (x - C (C u)) ^ 2
  let g := (C (C w) + y) ^ 2 - (C (C u) + x) * d
  d ^ a.natDegree * (a.eval₂ (C.comp C) x + C (C offset)) +
    ∑ i ∈ Finset.range (a.natDegree + 1), C (C (a.coeff i)) * g ^ i * d ^ (a.natDegree - i)

private theorem rankNumerator_eval (f : K →+* L) (a : K[X]) (u w offset : K)
    (x y : L) (distinct : x ≠ f u) :
    let d := (x - f u) ^ 2
    let g := (f w + y) ^ 2 - (f u + x) * d
    planeEval f x y (rankNumerator a u w offset) =
      d ^ a.natDegree * (a.eval₂ f x + f offset + a.eval₂ f (g / d)) := by
  let d := (x - f u) ^ 2
  let g := (f w + y) ^ 2 - (f u + x) * d
  change planeEval f x y (rankNumerator a u w offset) =
    d ^ a.natDegree * (a.eval₂ f x + f offset + a.eval₂ f (g / d))
  have evalC (a : K) : planeEval f x y (C (C a)) = f a := by simp [planeEval]
  have evalx : planeEval f x y (C (X : K[X])) = x := by simp [planeEval]
  have evaly : planeEval f x y X = y := by simp [planeEval]
  have subst : planeEval f x y (a.eval₂ (C.comp C) (C X)) = a.eval₂ f x := by
    rw [a.eval₂_eq_sum_range, a.eval₂_eq_sum_range, map_sum]
    simp only [map_mul, map_pow, RingHom.comp_apply, evalC, evalx]
  simp only [rankNumerator, map_add, map_sub, map_pow, map_mul, map_sum,
    subst, evalC, evalx, evaly]
  change d ^ a.natDegree * (a.eval₂ f x + f offset) +
    ∑ i ∈ Finset.range (a.natDegree + 1), f (a.coeff i) * g ^ i * d ^ (a.natDegree - i) = _
  rw [a.eval₂_eq_sum_range f (g / d)]
  simp only [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i mem => ?_
  have divNe : d ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr distinct)
  have exponent : a.natDegree = (a.natDegree - i) + i :=
    (Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp mem))).symm
  have expand : d ^ a.natDegree = d ^ (a.natDegree - i) * d ^ i := by
    rw [← pow_add, ← exponent]
  rw [expand, div_pow]
  field_simp

private theorem rankNumerator_nonzero_at_laurent_point (W : WeierstrassCurve.Affine K)
    [W.IsElliptic] (a1 : W.a₁ = 0) (a2 : W.a₂ = 0) (a3 : W.a₃ = 0)
    (two : (2 : K) ≠ 0) {u w : K} (fixed : W.Equation u w)
    (a : K[X]) (positive : 0 < a.natDegree) (offset : K) :
    ∃ x y : K⸨X⸩, y ^ 2 = (shortCubic W.a₄ W.a₆).aeval x ∧
      planeEval (algebraMap K K⸨X⸩) x y (rankNumerator a u w offset) ≠ 0 := by
  classical
  let f := algebraMap K K⸨X⸩
  let E := W.map f
  let v : Valuation K⸨X⸩ (WithZero (Multiplicative ℤ)) := Valued.v
  let _ : v.IsTrivialOn K := laurentValuationTrivialOnConstants
  have constantLe (b : K) : v (f b) ≤ 1 := by
    by_cases eq : b = 0
    · simp [f, eq]
    · rw [Valuation.IsTrivialOn.eq_one _ eq]
  have e1 : E.a₁ = 0 := by simp [E, f, WeierstrassCurve.map, a1]
  have e2 : E.a₂ = 0 := by simp [E, f, WeierstrassCurve.map, a2]
  have e3 : E.a₃ = 0 := by simp [E, f, WeierstrassCurve.map, a3]
  obtain ⟨P,Q,sum,affine,_,pole,regular⟩ := existsLaurentSplitOfAffinePoint W a1 a2 a3 two fixed
  change ∃ x y : K⸨X⸩, _
  cases P with
  | zero =>
    change (0 : E.Point).xRep 1 = 1 at affine
    rw [WeierstrassCurve.Affine.Point.xRep_zero] at affine
    exact (zero_ne_one (α := K⸨X⸩) affine).elim
  | some x y nonsingular =>
    change 1 < v x at pole
    have moving := nonsingular.1
    have curve : y ^ 2 = (shortCubic W.a₄ W.a₆).aeval x := by
      have eq := (E.equation_iff x y).mp moving
      simpa [shortCubic, E, f, e1, e2, e3, WeierstrassCurve.map, a1, a2, a3] using eq
    have distinct : x ≠ f u := by
      intro eq
      rw [eq] at pole
      exact (not_le_of_gt pole) (constantLe u)
    have q := eq_sub_of_add_eq' sum
    have Qabscissa : Q.xRep 0 = ((f w + y) ^ 2 - (f u + x) * (x - f u) ^ 2) / (x - f u) ^ 2 := by
      rw [q, show WeierstrassCurve.Affine.Point.some x y nonsingular = .mk moving from rfl,
        xRep_sub_short_fraction E e1 e2 e3 (fixed.map f) moving distinct]
      rfl
    have aNe : a ≠ 0 := by intro h; simp [h] at positive
    have valuePole : 1 < v (a.aeval x) := by
      rw [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ pole aNe]
      exact one_lt_pow₀ pole positive.ne'
    have small : v (f offset + a.aeval (Q.xRep 0)) ≤ 1 :=
      v.map_add_le (constantLe offset) (valuationAevalLeOne (K := K) v a regular)
    have valueNe : a.aeval x + (f offset + a.aeval (Q.xRep 0)) ≠ 0 := by
      intro hz
      have same := v.map_add_eq_of_lt_left (small.trans_lt valuePole)
      rw [hz, map_zero] at same
      exact (ne_of_gt (zero_le_one.trans_lt valuePole)) same.symm
    refine ⟨x,y,curve,?_⟩
    rw [rankNumerator_eval f a u w offset x y distinct]
    apply mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr distinct)))
    rw [← Qabscissa, add_assoc]
    simpa only [aeval_def] using valueNe

open scoped Classical in
/-- In a fixed-sum block, after the other coordinates are fixed, each
nonconstant polynomial rejects only finitely many choices of the moving
point. The last point is `T-P`, so both affine coordinates are included
in the same rank condition. -/
theorem fixedSumRankExceptions_finite (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (a1 : W.a₁ = 0) (a2 : W.a₂ = 0) (a3 : W.a₃ = 0) (two : (2 : K) ≠ 0)
    {u w : K} (fixed : W.Equation u w) (a : K[X]) (positive : 0 < a.natDegree) (offset : K) :
    ∃ forbidden : Set W.Point, forbidden.Finite ∧ ∀ P ∉ forbidden,
      P.xRep 1 = 1 ∧ ((WeierstrassCurve.Affine.Point.mk fixed : W.Point) - P).xRep 1 = 1 ∧
      a.eval (P.xRep 0) + offset +
        a.eval (((WeierstrassCurve.Affine.Point.mk fixed : W.Point) - P).xRep 0) ≠ 0 := by
  classical
  obtain ⟨x₀,y₀,curve,nonzero⟩ := rankNumerator_nonzero_at_laurent_point W a1 a2 a3 two fixed a positive offset
  let cubic := shortCubic W.a₄ W.a₆
  have oddDegree : Odd cubic.natDegree := by rw [shortCubic_natDegree]; decide
  obtain ⟨p, hp, roots⟩ := existsAbscissaPolynomial_of_nonzeroPlaneEval cubic oddDegree
    (rankNumerator a u w offset) (algebraMap K K⸨X⸩) (by simpa only [aeval_def] using curve) nonzero
  let forbidden := {0} ∪ {P : W.Point | P.xRep 0 = u} ∪
    ⋃ x ∈ {x : K | p.IsRoot x}, {P : W.Point | P.xRep 0 = x}
  have finite : (forbidden : Set W.Point).Finite :=
    ((Set.finite_singleton 0).union (W.finite_preimage_xRep0 u)).union
      ((finite_setOfPred_isRoot hp).biUnion (fun x _ => W.finite_preimage_xRep0 x))
  refine ⟨forbidden, finite, ?_⟩
  intro P good
  cases P with
  | zero => exact (good (Or.inl (Or.inl rfl))).elim
  | some x y nonsingular =>
    have moving := nonsingular.1
    have apart : x ≠ u := fun eq => good (Or.inl (Or.inr eq))
    have curve : y ^ 2 = cubic.eval x := by
      simpa [cubic, shortCubic, a1, a2, a3] using (W.equation_iff x y).mp moving
    have formula := xRep_sub_short_fraction W a1 a2 a3 fixed moving apart
    rw [show WeierstrassCurve.Affine.Point.some x y nonsingular = .mk moving from rfl, formula]
    refine ⟨rfl, rfl, ?_⟩
    intro zero
    have eq : planeEval (RingHom.id K) x y (rankNumerator a u w offset) = 0 := by
      rw [rankNumerator_eval (RingHom.id K) a u w offset x y apart]
      simp only [RingHom.id_apply, eval₂_id]
      apply mul_eq_zero_of_right
      exact zero
    exact good (Or.inr (Set.mem_iUnion₂.mpr ⟨x, roots x y curve eq, rfl⟩))

end RankExceptions

section FixedSumRank

variable {K : Type*} [Field K]

/-- The moving point and its forced complement in a fixed-sum block. -/
def twoPointCompletion {G : Type*} [Sub G] {m : ℕ} (T P : G) (middle : Fin m → G) :
    Fin (m + 2) → G := Fin.snoc (Fin.snoc middle P) (T - P)

open scoped Classical in
/-- A previous invertible power-sum minor can be enlarged by an affine
fixed-sum block at any point outside a finite exception set. -/
theorem fixedSumBlockDet_exceptions_finite (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (a1 : W.a₁ = 0) (a2 : W.a₂ = 0) (a3 : W.a₃ = 0) (two : (2 : K) ≠ 0)
    {m n : ℕ} {u w : K} (fixed : W.Equation u w) (middle : Fin m → W.Point)
    (middleAffine : ∀ j, (middle j).xRep 1 = 1) (arity : ((m + 2 : ℕ) : K) ≠ 0)
    (old : Matrix (Fin n) (Fin (n + 1)) K) (previous : (old.submatrix id Fin.castSucc).det ≠ 0) :
    let T : W.Point := .mk fixed
    ∃ forbidden : Set W.Point, forbidden.Finite ∧ ∀ P ∉ forbidden,
      (∀ j, (twoPointCompletion T P middle j).xRep 1 = 1) ∧
      (Matrix.of (Fin.cons (fun k : Fin (n + 1) =>
        ∑ j, (twoPointCompletion T P middle j).xRep 0 ^ k.val) (fun i j => old i j))).det ≠ 0 := by
  classical
  let T : W.Point := .mk fixed
  let coefficient (j : Fin (n + 1)) : K := (-1) ^ j.val * (old.submatrix id j.succAbove).det
  let a : K[X] := ∑ i : Fin (n + 1), monomial i.val (coefficient i)
  have a_eval (x : K) : a.eval x = ∑ i : Fin (n + 1), coefficient i * x ^ i.val := by
    simp only [a, eval_finsetSum, eval_monomial]
  have aNe : a ≠ 0 := by
    have cNe : coefficient (Fin.last n) ≠ 0 := by
      exact mul_ne_zero (pow_ne_zero _ (by simp)) (by simpa using previous)
    intro az
    apply cNe
    have az' := congrArg (fun p : K[X] => p.coeff (Fin.last n).val) az
    simp only [a, finsetSum_coeff, coeff_zero] at az'
    rw [Finset.sum_eq_single (Fin.last n)] at az'
    · simpa using az'
    · intro j _ h
      have diff : (Fin.last n).val ≠ j.val := fun eq => h (Fin.ext eq.symm)
      exact coeff_monomial_of_ne _ diff
    · simp
  have expansion (P : W.Point) :
      (Matrix.of (Fin.cons (fun k : Fin (n + 1) =>
        ∑ j, (twoPointCompletion T P middle j).xRep 0 ^ k.val) (fun i j => old i j))).det =
        ∑ j, a.eval ((twoPointCompletion T P middle j).xRep 0) := by
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of (Fin.cons (fun k => ∑ j, (twoPointCompletion T P middle j).xRep 0 ^ k.val)
        (fun i j => old i j))
    change M.det = _
    have head (k : Fin (n + 1)) : M 0 k =
        ∑ j, (twoPointCompletion T P middle j).xRep 0 ^ k.val := rfl
    have tail (k : Fin (n + 1)) : M.submatrix Fin.succ k.succAbove = old.submatrix id k.succAbove := by
      ext i j
      rfl
    simp only [Matrix.det_succ_row_zero, head, tail, a_eval, coefficient]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl fun i _ => ?_
    apply Finset.sum_congr rfl fun j _ => ?_
    ring
  have affineBlock {P : W.Point} (left : P.xRep 1 = 1) (right : (T-P).xRep 1 = 1) :
      ∀ j, (twoPointCompletion T P middle j).xRep 1 = 1 := by
    intro j
    refine Fin.lastCases (motive := fun j => (twoPointCompletion T P middle j).xRep 1 = 1)
      ?_ (fun i => ?_) j
    · simpa [twoPointCompletion] using right
    · refine Fin.lastCases (motive := fun i => (twoPointCompletion T P middle i.castSucc).xRep 1 = 1)
        ?_ (fun k => ?_) i
      · simpa [twoPointCompletion] using left
      · simpa [twoPointCompletion] using middleAffine k
  by_cases degree : a.natDegree = 0
  · refine ⟨{0,T}, (Set.finite_singleton _).insert _, ?_⟩
    intro P good
    have left : P ≠ 0 := fun h => good (Or.inl h)
    have right : T-P ≠ 0 := fun h => good (Or.inr (sub_eq_zero.mp h).symm)
    have pointAffine (p : W.Point) (ne : p ≠ 0) : p.xRep 1 = 1 := by
      cases p with
      | zero => exact (ne rfl).elim
      | some => rfl
    refine ⟨affineBlock (pointAffine P left) (pointAffine (T-P) right), ?_⟩
    rw [expansion P, eq_C_of_natDegree_eq_zero degree]
    have cNe : a.coeff 0 ≠ 0 := by
      intro zero
      exact aNe (by rw [eq_C_of_natDegree_eq_zero degree, zero, map_zero])
    simpa [nsmul_eq_mul] using mul_ne_zero arity cNe
  · let offset := ∑ j, a.eval ((middle j).xRep 0)
    obtain ⟨bad, finite, proper⟩ := fixedSumRankExceptions_finite W a1 a2 a3 two fixed a
      (Nat.pos_of_ne_zero degree) offset
    refine ⟨bad, finite, ?_⟩
    intro P good
    obtain ⟨left, right, rank⟩ := proper P good
    refine ⟨affineBlock left right, ?_⟩
    rw [expansion P, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [twoPointCompletion, Fin.snoc_last, Fin.snoc_castSucc]
    simpa only [offset, add_comm (a.eval (P.xRep 0))] using rank

end FixedSumRank

section BoundedRelations

variable {G : Type*} [AddCommGroup G]

/-- Independence for the bounded integer relations in the specialization. -/
def BoundedRelationIndependent {n : ℕ} (bound : ℕ) (points : Fin n → G) : Prop :=
  ∀ a : Fin n → ℤ, (∀ i, (a i).natAbs ≤ bound) →
    (∑ i, a i • points i) = 0 → a = 0

/-- Once a tuple avoids bounded relations, one more point keeps this
property outside a finite set of multiplication fibres. -/
theorem boundedRelationIndependent_snoc_except_finite {n bound : ℕ} (points : Fin n → G)
    (indep : BoundedRelationIndependent bound points)
    (fibre : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ bound → ∀ g : G, {x : G | m • x = g}.Finite) :
    ∃ forbidden : Set G, forbidden.Finite ∧
      ∀ x ∉ forbidden, BoundedRelationIndependent bound (Fin.snoc points x) := by
  classical
  let C := ↥(Finset.Icc (-(bound : ℤ)) (bound : ℤ))
  let bad (a : Fin (n + 1) → C) : Set G := if (a (Fin.last n) : ℤ) = 0 then ∅
    else {x | (a (Fin.last n) : ℤ) • x = -(∑ i : Fin n, (a i.castSucc : ℤ) • points i)}
  have finiteBad (a : Fin (n + 1) → C) : (bad a).Finite := by
    unfold bad
    split
    · exact Set.finite_empty
    · rename_i nonzero
      apply fibre _ nonzero
      have range := Finset.mem_Icc.mp (a (Fin.last n)).property
      omega
  refine ⟨⋃ a, bad a, Set.finite_iUnion finiteBad, ?_⟩
  intro x good coefficient fits relation
  have split : (∑ i : Fin n, coefficient i.castSucc • points i) +
      coefficient (Fin.last n) • x = 0 := by
    simpa only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc] using relation
  have lastZero : coefficient (Fin.last n) = 0 := by
    by_contra! nonzero
    let a : Fin (n + 1) → C := fun i => ⟨coefficient i, Finset.mem_Icc.mpr (by have := fits i; omega)⟩
    apply good
    apply Set.mem_iUnion.mpr
    refine ⟨a, ?_⟩
    simp only [bad, a, ite_eq_right nonzero, Set.mem_ofPred_eq]
    exact eq_neg_of_add_eq_zero_right split
  have priorZero : (fun i : Fin n => coefficient i.castSucc) = 0 := by
    apply indep _ (fun i => fits i.castSucc)
    simpa [lastZero] using split
  funext i
  refine Fin.lastCases (motive := fun i => coefficient i = 0) lastZero (fun j => ?_) i
  exact congrFun priorZero j

/-- A finite exception set for a rank gain can be avoided at the same
time as all bounded signed relations. -/
theorem exists_independent_snoc_avoiding_finite [Infinite G] {n bound : ℕ} (points : Fin n → G)
    (indep : BoundedRelationIndependent bound points)
    (fibre : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ bound → ∀ g : G, {x : G | m • x = g}.Finite)
    (exception : Set G) (finiteException : exception.Finite) :
    ∃ x ∉ exception, BoundedRelationIndependent bound (Fin.snoc points x) := by
  obtain ⟨forbidden, finiteForbidden, preservation⟩ :=
    boundedRelationIndependent_snoc_except_finite points indep fibre
  obtain ⟨x, outside⟩ := (finiteException.union finiteForbidden).exists_notMem
  exact ⟨x, fun h => outside (Or.inl h), preservation x (fun h => outside (Or.inr h))⟩

theorem exists_independent_append [Infinite G] {n bound : ℕ} (points : Fin n → G)
    (indep : BoundedRelationIndependent bound points)
    (fibre : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ bound → ∀ g : G, {x : G | m • x = g}.Finite)
    (m : ℕ) : ∃ extra : Fin m → G, BoundedRelationIndependent bound (Fin.append points extra) := by
  induction m with
  | zero => exact ⟨Fin.elim0, by simpa using indep⟩
  | succ m prev =>
    obtain ⟨extra, hextra⟩ := prev
    obtain ⟨x, _, hx⟩ := exists_independent_snoc_avoiding_finite (Fin.append points extra)
      hextra fibre ∅ Set.finite_empty
    exact ⟨Fin.snoc extra x, by rw [Fin.append_snoc]; exact hx⟩

theorem BoundedRelationIndependent.ne_zero {n bound : ℕ} {points : Fin n → G}
    (indep : BoundedRelationIndependent bound points) (boundPos : 0 < bound) (k : Fin n) : points k ≠ 0 := by
  classical
  intro zero
  let c : Fin n → ℤ := Pi.single k 1
  have h := indep c (fun i => by
    by_cases eq : i = k <;> simp [c, eq, Nat.one_le_of_lt boundPos])
    (by simp [c, Pi.single_apply, ite_smul, zero])
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [c] using congrFun h k)

theorem BoundedRelationIndependent.sub_sum_append_ne_zero {n m bound : ℕ}
    {points : Fin n → G} {extra : Fin m → G}
    (indep : BoundedRelationIndependent bound (Fin.append points extra))
    (boundPos : 0 < bound) (k : Fin n) : points k - ∑ j, extra j ≠ 0 := by
  classical
  intro zero
  let c : Fin (n + m) → ℤ := Fin.append (Pi.single k 1) (fun _ => -1)
  have bounds (i : Fin (n+m)) : (c i).natAbs ≤ bound := by
    refine Fin.addCases (motive := fun i => (c i).natAbs ≤ bound) ?_ ?_ i
    · intro l
      by_cases eq : l = k <;> simp [c, eq, Nat.one_le_of_lt boundPos]
    · simp [c, Nat.one_le_of_lt boundPos]
  have sum : (∑ i, c i • Fin.append points extra i) = 0 := by
    rw [Fin.sum_univ_add]
    simpa [c, Pi.single_apply, ite_smul, sub_eq_add_neg] using zero
  have h := indep c bounds sum
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [c] using congrFun h (Fin.castAdd m k))

end BoundedRelations

section AppendFixedSumBlock

variable {K : Type*} [Field K] [IsAlgClosed K]

open scoped Classical in
/-- Choose one whole fixed-sum block on the curve. The new free points
preserve all bounded signed-relation exclusions, and the block itself
raises the determinant rank. -/
theorem exists_genericFixedSumBlock (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (a1 : W.a₁ = 0) (a2 : W.a₂ = 0) (a3 : W.a₃ = 0) (two : (2 : K) ≠ 0)
    {m n s bound : ℕ} (points : Fin s → W.Point) (target : Fin s) (boundPos : 0 < bound)
    (indep : BoundedRelationIndependent bound points)
    (fibre : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ bound → ∀ g : W.Point, {x : W.Point | k • x = g}.Finite)
    (arity : ((m + 2 : ℕ) : K) ≠ 0) (old : Matrix (Fin n) (Fin (n + 1)) K)
    (previous : (old.submatrix id Fin.castSucc).det ≠ 0) :
    ∃ free : Fin (m+1) → W.Point, BoundedRelationIndependent bound (Fin.append points free) ∧
      let block : Fin (m+2) → W.Point := Fin.lastCases (points target - ∑ j, free j) free
      (∀ j, (block j).xRep 1 = 1) ∧
        (Matrix.of (Fin.cons (fun k : Fin (n + 1) => ∑ j, (block j).xRep 0 ^ k.val)
          (fun i j => old i j))).det ≠ 0 := by
  classical
  have surjective : Function.Surjective (fun P : W.Point => P.xRep 0) := by
    intro x
    obtain ⟨P, h⟩ := pointAbscissaSurjective (W := W) (some x)
    have pair := congrArg semaevProjectivePair h
    rw [semaevProjectivePair_abscissa] at pair
    exact ⟨P, congrArg Prod.fst pair⟩
  let _ : Infinite W.Point := Infinite.of_surjective _ surjective
  obtain ⟨middle, hm⟩ := exists_independent_append points indep fibre m
  have remainderNe := hm.sub_sum_append_ne_zero boundPos target
  have affine (P : W.Point) (ne : P ≠ 0) : P.xRep 1 = 1 := by
    cases P with
    | zero => exact (ne rfl).elim
    | some => rfl
  have middleAffine (i : Fin m) : (middle i).xRep 1 = 1 := by
    apply affine
    simpa using hm.ne_zero boundPos (Fin.natAdd s i)
  obtain ⟨u,w,fixed,equal⟩ : ∃ u w : K, ∃ fixed : W.Equation u w,
      (WeierstrassCurve.Affine.Point.mk fixed : W.Point) = points target - ∑ j, middle j := by
    cases h : (points target - ∑ j, middle j) with
    | zero => exact (remainderNe h).elim
    | some x y on => exact ⟨x,y,on.1,rfl⟩
  obtain ⟨bad, finite, rank⟩ := fixedSumBlockDet_exceptions_finite W a1 a2 a3 two fixed
    middle middleAffine arity old previous
  obtain ⟨P, good, strong⟩ := exists_independent_snoc_avoiding_finite (Fin.append points middle)
    hm fibre bad finite
  refine ⟨Fin.snoc middle P, by rw [Fin.append_snoc]; exact strong, ?_⟩
  have blockEq : Fin.lastCases (points target - ∑ j, Fin.snoc middle P j) (Fin.snoc middle P) =
      twoPointCompletion (.mk fixed) P middle := by
    unfold twoPointCompletion
    have sum : (∑ j, Fin.snoc middle P j) = (∑ j, middle j) + P := by
      simp [Fin.sum_univ_castSucc]
    rw [sum, equal, sub_add_eq_sub_sub]
    let T' := points target - ∑ j, middle j - P
    let p : Fin (m+2) → W.Point := Fin.lastCases T' (Fin.snoc middle P)
    let q : Fin (m+2) → W.Point := Fin.snoc (Fin.snoc middle P) T'
    change p = q
    funext i
    exact Fin.lastCases (motive := fun j => p j = q j) (by simp [p, q]) (fun j => by simp [p, q]) i
  rw [blockEq]
  exact rank P good

end AppendFixedSumBlock

section NoUnintendedZeros

variable {B R G : Type*} [Fintype B] [Fintype R] [AddCommGroup G]

/-- Independence required of the target, the free coordinates of each
block, and the reserve points. The last point of each block is forced. -/
def FixedSumParametersIndependent {r : ℕ} (bound : ℕ)
    (T : G) (free : B → Fin r → G) (reserve : R → G) : Prop :=
  ∀ (t : ℤ) (a : B → Fin r → ℤ) (c : R → ℤ),
    t.natAbs ≤ bound → (∀ b i, (a b i).natAbs ≤ bound) → (∀ j, (c j).natAbs ≤ bound) →
    t • T + (∑ b, ∑ i, a b i • free b i) + (∑ j, c j • reserve j) = 0 →
    t = 0 ∧ (∀ b i, a b i = 0) ∧ ∀ j, c j = 0

/-- At a specialization with bounded independence, no unintended signed
relation survives among the nodes of any test grid. This uses only
integer coefficients of magnitude at most twice the block length. -/
theorem testTupleUnique_of_boundedRelations {r : ℕ} (T : G) (free : B → Fin r → G)
    (reserve : R → G) (independent : FixedSumParametersIndependent (2 * (r + 1)) T free reserve)
    (b : B) (tuple : Fin (r + 1) → BlockLabel B R (r + 1)) (sign : Fin (r + 1) → ℤ)
    (unitSign : ∀ j, (sign j).natAbs = 1) {ε : ℤ} (unitTarget : ε.natAbs = 1)
    (allowed : ∀ j, tuple j = .inl (b, j) ∨ ∃ a, tuple j = .inr a)
    (relation : (∑ j, sign j • pointOfLabel T free reserve (tuple j)) = ε • T) :
    tuple = fun j => .inl (b, j) := by
  classical
  let c := signedCount tuple sign
  have budget : (∑ l, (c l).natAbs) ≤ r + 1 := signedCountBudget tuple sign unitSign
  have single (l : BlockLabel B R (r+1)) : (c l).natAbs ≤ r + 1 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans budget
  let lastLabel (h : B) : BlockLabel B R (r+1) := .inl (h, Fin.last r)
  have lastInj : Function.Injective lastLabel := by
    intro a b same
    simpa [lastLabel] using same
  have lastBudget : (∑ h, (c (lastLabel h)).natAbs) ≤ r + 1 := by
    let lastEmbedding : B ↪ BlockLabel B R (r+1) := ⟨lastLabel,lastInj⟩
    calc
      (∑ h, (c (lastLabel h)).natAbs) =
          ∑ l ∈ Finset.univ.map lastEmbedding, (c l).natAbs := by rw [Finset.sum_map]; rfl
      _ ≤ _ := (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans budget
  have expanded := (sumSignedCounts tuple sign (pointOfLabel T free reserve)).trans relation
  change (∑ l, c l • pointOfLabel T free reserve l) = ε • T at expanded
  rw [expandBlockSum] at expanded
  have canceled : ((∑ h, c (lastLabel h)) - ε) • T +
      (∑ h, ∑ j, (c (.inl (h, j.castSucc)) - c (lastLabel h)) • free h j) +
      (∑ j, c (.inr j) • reserve j) = 0 := by
    rw [sub_smul]
    calc
      _ = ((∑ h, c (lastLabel h)) • T +
        (∑ h, ∑ j, (c (.inl (h, j.castSucc)) - c (lastLabel h)) • free h j) +
        (∑ j, c (.inr j) • reserve j)) - ε • T := by abel
      _ = 0 := sub_eq_zero.mpr expanded
  have tBound : ((∑ h, c (lastLabel h)) - ε).natAbs ≤ 2 * (r + 1) := by
    have addBound := Int.natAbs_add_le (∑ h, c (lastLabel h)) (-ε)
    have sumBound := Int.natAbs_sum_le Finset.univ (fun h => c (lastLabel h))
    rw [Int.natAbs_neg, unitTarget] at addBound
    omega
  have freeBound (h : B) (j : Fin r) :
      (c (.inl (h, j.castSucc)) - c (lastLabel h)).natAbs ≤ 2 * (r + 1) := by
    have addBound := Int.natAbs_add_le (c (.inl (h, j.castSucc))) (-c (lastLabel h))
    have first := single (.inl (h, j.castSucc))
    have second := single (lastLabel h)
    rw [Int.natAbs_neg] at addBound
    omega
  obtain ⟨sumZero, freeZero, _⟩ := independent _ _ _ tBound freeBound
    (fun j => (single (.inr j)).trans (by omega)) canceled
  have blockCounts (h : B) (j : Fin (r+1)) : c (.inl (h,j)) = c (lastLabel h) :=
    Fin.lastCases rfl (fun i => sub_eq_zero.mp (freeZero h i)) j
  obtain ⟨h, inside, _⟩ := occurrencesExhaustBlock (Nat.succ_pos r) tuple sign unitSign
    (fun h => c (lastLabel h)) unitTarget (sub_eq_zero.mp sumZero) blockCounts
  funext j
  rcases allowed j with current | ⟨a, outside⟩
  · exact current
  · obtain ⟨k, hk⟩ := inside j
    rw [hk] at outside
    cases outside

end NoUnintendedZeros

section DesignatedZeros

variable {K B R : Type*} [Field K] [IsAlgClosed K] [Fintype B] [Fintype R]

open scoped Classical in
/-- At a fixed-sum specialization with bounded independent parameters,
the concrete Semaev source vanishes only on the ordered designated tuple
of each block's test grid. -/
theorem recursiveSemaevZeroIffDesignatedTuple (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    {r : ℕ} (T : W.Point) (free : B → Fin r → W.Point) (reserve : R → W.Point)
    (independent : FixedSumParametersIndependent (2 * (r + 1)) T free reserve)
    (t : K) (x : BlockLabel B R (r+1) → K) (tLift : pointAbscissa T = some t)
    (lift : ∀ l, pointAbscissa (pointOfLabel T free reserve l) = some (x l))
    (b : B) (tuple : Fin (r + 1) → BlockLabel B R (r + 1))
    (allowed : ∀ j, tuple j = .inl (b, j) ∨ ∃ a, tuple j = .inr a) :
    MvPolynomial.eval (Fin.snoc (x ∘ tuple) t) (recursiveSemaevAffine r W) = 0 ↔
      tuple = fun j => .inl (b, j) := by
  classical
  have tupleGeometry : (fun j => some (Fin.snoc (α := fun _ => K) (x ∘ tuple) t j)) =
      Fin.snoc (α := fun _ => Option K) (fun j => some (x (tuple j))) (some t) := by
    funext j
    refine Fin.lastCases (motive := fun i => some (Fin.snoc (α := fun _ => K) (x ∘ tuple) t i) =
      Fin.snoc (α := fun _ => Option K) (fun j => some (x (tuple j))) (some t) i) ?_ (fun i => ?_) j
    · simp
    · simp [Function.comp_def]
  rw [recursiveSemaevAffineZeroIffSignedSum, tupleGeometry, signedSumZeroSnoc]
  constructor
  · rintro ⟨P, abscissa, target⟩
    have representation (j : Fin (r + 1)) : ∃ sign : ℤ, sign.natAbs = 1 ∧
        P j = sign • pointOfLabel T free reserve (tuple j) := by
      rcases (pointAbscissaEqIff _ _).mp ((abscissa j).trans (lift (tuple j)).symm) with eq | eq
      · exact ⟨1, rfl, by simpa using eq⟩
      · exact ⟨-1, rfl, by simpa using eq⟩
    choose sign signUnit representation using representation
    have sumTarget : pointAbscissa (∑ j, P j) = pointAbscissa T :=
      (by simpa only [pointAbscissaNeg] using target.trans tLift.symm)
    rcases (pointAbscissaEqIff _ _).mp sumTarget with sum | sum
    · apply testTupleUnique_of_boundedRelations T free reserve independent b tuple sign signUnit
        (ε := 1) rfl allowed
      simpa only [representation, one_zsmul] using sum
    · apply testTupleUnique_of_boundedRelations T free reserve independent b tuple sign signUnit
        (ε := -1) rfl allowed
      simpa only [representation, neg_one_zsmul] using sum
  · intro exactTuple
    rw [exactTuple]
    refine ⟨fun j => pointOfLabel T free reserve (.inl (b,j)), fun j => lift _, ?_⟩
    rw [designatedBlockSumsToTarget, pointAbscissaNeg, tLift]

end DesignatedZeros

section TargetPolynomial

universe u

variable {K : Type u} [Field K]

private theorem finite_abscissaFibre (W : WeierstrassCurve.Affine K) (x : Option K) :
    {P : W.Point | pointAbscissa P = x}.Finite := by
  cases x with
  | none =>
    apply (Set.finite_singleton (0 : W.Point)).subset
    intro P hp
    cases P with
    | zero => rfl
    | some x y h => simp [pointAbscissa] at hp
  | some x =>
    apply (W.finite_preimage_xRep x).subset
    intro P hp
    have pair := congrArg semaevProjectivePair hp
    rw [semaevProjectivePair_abscissa] at pair
    ext i
    fin_cases i
    · exact congrArg Prod.fst pair
    · exact congrArg Prod.snd pair

/-- Fixing all input abscissas, including repeated labels and infinity,
leaves a nonzero polynomial in the target. The finite set of possible
targets is obtained from the finite fibres of the abscissa map. -/
theorem recursiveSemaevSlice_ne_zero_of_projective_inputs [IsAlgClosed K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (n : ℕ) (x : Fin (n + 1) → Option K) :
    recursiveSemaevSlice n W (semaevProjectivePair ∘ x) ≠ 0 := by
  classical
  let L (i : Fin (n + 1)) := {P : W.Point // pointAbscissa P = x i}
  let _ (i : Fin (n+1)) : Finite (L i) := finite_abscissaFibre W (x i)
  let targets : Set K := Set.range fun P : (i : Fin (n + 1)) → L i => (∑ i, (P i).val).xRep 0
  have finite : targets.Finite := Set.finite_range _
  obtain ⟨t, outside⟩ := finite.exists_notMem
  intro zero
  have rt : projectiveRoot (recursiveSemaevSlice n W (semaevProjectivePair ∘ x)) (2^n) (some t) := by
    rw [zero]
    simp [projectiveRoot, IsRoot]
  rw [recursiveSemaevSlice_root] at rt
  have zeroAt : recursiveSemaev n W (semaevProjectivePair ∘ Fin.snoc x (some t)) = 0 := by
    convert rt using 2
    funext i
    refine Fin.lastCases (motive := fun i => _ = _) ?_ (fun j => ?_) i
    · simp
    · simp [Function.comp_def]
  obtain ⟨pts, lifts, sum⟩ := (signedSumZeroSnoc x (some t)).mp
    ((recursiveSemaevZeroIffSignedSum (W := W) n (Fin.snoc x (some t))).mp zeroAt)
  apply outside
  refine ⟨fun i => ⟨pts i, lifts i⟩, ?_⟩
  change (∑ i, pts i).xRep 0 = t
  have abscissa : pointAbscissa (∑ i, pts i) = some t := by simpa only [pointAbscissaNeg] using sum
  have pair := congrArg semaevProjectivePair abscissa
  rw [semaevProjectivePair_abscissa] at pair
  exact congrArg Prod.fst pair

/-- The same target nonvanishing over the coefficient field follows by
mapping into an algebraically closed extension. -/
theorem recursiveSemaevSlice_ne_zero_after_affine_specialization {F : Type u} [Field F]
    [IsAlgClosed K] (φ : F →+* K) (W : WeierstrassCurve F) [(W.map φ).IsElliptic]
    (n : ℕ) (x : Fin (n + 1) → F) : recursiveSemaevSlice n W (fun i => (x i, 1)) ≠ 0 := by
  intro zero
  have mapped := congrArg (Polynomial.map φ) zero
  rw [recursiveSemaevSlice_map, Polynomial.map_zero] at mapped
  apply recursiveSemaevSlice_ne_zero_of_projective_inputs (W.map φ) n (fun i => some (φ (x i)))
  convert mapped using 2
  funext i
  simp [semaevProjectivePair, mapSemaevPair]

/-- The source-zero part of the stencil's bad event, with any family of
test tuples that is fixed before the independent target is drawn. -/
theorem recursiveSemaevTestTargetZeroCount {F : Type u} [Field F] [Fintype F]
    {Ω J : Type*} [Fintype Ω] [Fintype J] [IsAlgClosed K] (φ : F →+* K)
    (W : WeierstrassCurve F) [(W.map φ).IsElliptic] (n : ℕ)
    (inputs : Ω → J → Fin (n+1) → F) :
    Nat.card {draw : Ω × F // ∃ j, MvPolynomial.eval (inputs draw.1 j)
      (recursiveSemaevAt n W draw.2) = 0} ≤ Fintype.card Ω * (Fintype.card J * 2^n) := by
  have same (draw : Ω × F) (j : J) : MvPolynomial.eval (inputs draw.1 j)
      (recursiveSemaevAt n W draw.2) =
      (recursiveSemaevSlice n W (fun i => (inputs draw.1 j i,1))).eval draw.2 := by
    rw [recursiveSemaevAt_eval_law, recursiveSemaevSlice_eval]
  simp_rw [same]
  exact targetRootUnionCount (fun x j => recursiveSemaevSlice n W (fun i => (inputs x j i,1)))
    (2^n) (fun x j => recursiveSemaevSlice_ne_zero_after_affine_specialization φ W n (inputs x j))
    (fun x j => (recursiveSemaevSlice_degree_and_infinity n W (fun i => (inputs x j i,1))).1)

end TargetPolynomial

end

end SemaevLastFall
