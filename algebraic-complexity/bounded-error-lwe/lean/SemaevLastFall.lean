module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-!
# The Last-Fall Degree of Semaev Systems on Random Shared Grids

Algebraic lemmas from the paper by Tux Pacific (tux@entropy.xyz).

Sections 2 and 4–6 supply the definitions and notation below. The companion
modules develop the polynomial source, the grid derivations, and the
determinant and sampling estimates.
-/

@[expose] public section

namespace SemaevLastFall

open scoped BigOperators Matrix

/-! ## Section 2. Degree-capped derivations -/

section Derivations

variable {F R J : Type*} [Field F] [AddCommGroup R] [Module F R]

/-- The closure defining `V_D` in Section 2. The seed set and `legal`
encode the total-degree cap on inputs and multiplication, respectively. -/
inductive Derivable (seeds : Set R) (legal : J → R → Prop)
    (multiply : J → R →ₗ[F] R) : R → Prop where
  | seed {row : R} : row ∈ seeds → Derivable seeds legal multiply row
  | add {left right : R} : Derivable seeds legal multiply left →
      Derivable seeds legal multiply right → Derivable seeds legal multiply (left+right)
  | smul (a : F) {row : R} : Derivable seeds legal multiply row →
      Derivable seeds legal multiply (a • row)
  | mul (j : J) {row : R} : legal j row → Derivable seeds legal multiply row →
      Derivable seeds legal multiply (multiply j row)

end Derivations

/-! ## Section 4. The cohomological coefficient test -/

section CoefficientTest

/-- The scalar identity underlying the pair-difference expression for the
polarization in Lemma 3. The numerical line-bundle identity uses the theorem of the cube. -/
theorem diagonalDifference {I R : Type*} [Fintype I] [CommRing R] (x : I → R) :
    (∑ i, ∑ j, (x i - x j)^2) =
      2 * ((Fintype.card I : R) * (∑ i, (x i)^2) - (∑ i, x i)^2) := by
  classical
  have cross : (∑ i, ∑ j, x i * x j * 2) = (∑ i, x i)^2 * 2 := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  ring_nf
  rw [cross]

/-- Inequality (1) makes `2*m*(m*A-k*B')`, the coefficient of the product
polarization on the inverse restricted bundle, positive. Here `B` denotes `B'`. -/
theorem positiveProductPolarization {k m A B : ℤ}
    (positive : 0 < m) (budget : k*B < m*A) :
    0 < 2*m*(m*A-k*B) :=
  mul_pos (mul_pos (by decide) positive) (sub_pos.mpr budget)

end CoefficientTest

/-! ## Section 5. The support invariant -/

section Support

variable {I : Type*}

/-- The slots with exponent at least `threshold`. Section 5 uses `H = C+1`
for the high exponents and `C` for the threshold in Lemma 4. -/
def largeAxes [Fintype I] (threshold : ℕ) (exponent : I → ℕ) : Finset I :=
  Finset.univ.filter fun i => threshold ≤ exponent i

/-- With `halfN = N/2` and `w = N-H-d`, the untested exponents stay below `N`
and the coefficient test satisfies (1) with `b = C`. -/
theorem coefficientTestBudget {N halfN C d H w k m : ℕ} (half : 2*halfN = N)
    (clamp : C+2*d = halfN) (high : H = C+1) (positive : 0 < d)
    (angular : 0 < k) (room : k ≤ m) (width : w = N-H-d) :
    C+d < N ∧ 0 < w ∧ k*(C+d) < m*(w+1) := by
  have shift : w+1 = halfN+d := by omega
  have strict : C+d < halfN+d := by omega
  refine ⟨by omega, by omega, ?_⟩
  rw [shift]
  exact (Nat.mul_lt_mul_of_pos_left strict angular).trans_le
    (Nat.mul_le_mul_right _ room)

/-- The cutoff `D₀ = (K+1)(C+d)` in Theorem 1 is at least `(r−2)N/4`. -/
theorem lowerBoundScale {r d N halfN C K : ℕ} (arity : 2 ≤ r)
    (total : N = r*d) (half : 2*halfN = N) (clamp : C+2*d = halfN)
    (count : r ≤ 2*(K+1)) : (r-2)*N ≤ 4*((K+1)*(C+d)) := by
  have core : 2*(C+d)+2*d = N := by omega
  have factor : (r-2)*N = r*(2*(C+d)) := by
    have split : (r-2)*N+2*N = r*N := by
      rw [← Nat.add_mul, Nat.sub_add_cancel arity]
    have expand : r*(2*(C+d))+2*N = r*N := by
      calc
        _ = r*(2*(C+d)+2*d) := by rw [total]; ring
        _ = r*N := by rw [core]
    omega
  rw [factor]
  calc
    r*(2*(C+d)) ≤ (2*(K+1))*(2*(C+d)) := Nat.mul_le_mul_right _ count
    _ = 4*((K+1)*(C+d)) := by ring

/-- In Lemma 4, the selected `K+1` slots alone already exceed the cap. -/
theorem retainedSliceOverCap (core : Finset I) (output : I → ℕ) {K C d D : ℕ}
    (size : core.card = K+1) (cap : D < (K+1)*(C+d))
    (retained : ∀ i ∈ core, C+d ≤ output i) : D < ∑ i ∈ core, output i := by
  calc
    D < (K+1)*(C+d) := cap
    _ = ∑ _i ∈ core, (C+d) := by simp [size]
    _ ≤ ∑ i ∈ core, output i := Finset.sum_le_sum retained

/-- The coefficient read in Lemma 4 forces high input exponents on the first
`k` selected slots. By maximality, the other selected slots have input exponent
`C` and source exponent `d`. All slots outside the first `k` avoid grid reduction. -/
theorem coefficientSliceSupport [Fintype I] [DecidableEq I] (selected tested : Finset I)
    (input source output : I → ℕ) {C d N : ℕ}
    (sourceBound : ∀ i, source i ≤ d)
    (reduction : ∀ i, output i ≤ input i + source i)
    (retainedSelected : ∀ i ∈ selected, C+d ≤ output i)
    (retainedTested : ∀ i ∈ tested, C+1+d ≤ output i)
    (maximal : selected ⊆ largeAxes C input → (largeAxes (C+1) input).card ≤ tested.card)
    (unwrapped : C+d < N) :
    tested ⊆ largeAxes (C+1) input ∧
      (∀ i ∈ selected, i ∉ tested → input i = C ∧ source i = d) ∧
      (∀ i ∉ tested, input i ≤ C ∧ input i + source i < N) := by
  have selectedInputs : selected ⊆ largeAxes C input := by
    intro i hi
    have h₁ := retainedSelected i hi
    have h₂ := reduction i
    have h₃ := sourceBound i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have high : tested ⊆ largeAxes (C+1) input := by
    intro i hi
    have h₁ := retainedTested i hi
    have h₂ := reduction i
    have h₃ := sourceBound i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have highSlots : tested = largeAxes (C+1) input :=
    Finset.eq_of_subset_of_card_le high (maximal selectedInputs)
  have low (i : I) (outside : i ∉ tested) : input i ≤ C := by
    by_contra! highInput
    apply outside
    rw [highSlots]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  refine ⟨high, ?_, ?_⟩
  · intro i hi outside
    have h₁ := retainedSelected i hi
    have h₂ := reduction i
    have h₃ := sourceBound i
    have h₄ := low i outside
    omega
  · intro i outside
    have h₁ := low i outside
    have h₂ := sourceBound i
    exact ⟨h₁, by omega⟩

/-- After Lemma 4, coordinate multiplication followed by grid reduction
preserves the mask because it increases each exponent by at most one. -/
theorem coordinateStepPreservesMask [Fintype I] (input output : I → ℕ) (C K : ℕ)
    (near : (largeAxes C input).card ≤ K) (shift : ∀ i, output i ≤ input i+1) :
    (largeAxes (C+1) output).card ≤ K := by
  have subset : largeAxes (C+1) output ⊆ largeAxes C input := by
    intro i hi
    have high := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := shift i; omega⟩
  exact (Finset.card_le_card subset).trans near

end Support

section TrackedWitnesses

variable {F R W A J : Type*} [Field F]
  [AddCommGroup R] [Module F R] [AddCommGroup W] [Module F W]
  [AddCommGroup A] [Module F A]

/-- The derivation induction at the end of Section 5. The hypotheses give
the seed witnesses and the update under a legal multiplication. The invariant
is that the witness `q` is masked and `NF(Sq)` equals the row's normal form. -/
theorem trackedWitness {seeds : Set R} {legal : J → R → Prop}
    {multiply : J → R →ₗ[F] R} (normal : R →ₗ[F] A) (source : W →ₗ[F] A)
    (mask : Submodule F W) (update : J → W →ₗ[F] W)
    (seedWitness : ∀ row ∈ seeds, ∃ q ∈ mask, source q = normal row)
    (legalStep : ∀ j row q, legal j row → q ∈ mask → source q = normal row →
      update j q ∈ mask ∧ source (update j q) = normal (multiply j row))
    {row : R} (history : Derivable seeds legal multiply row) :
    ∃ q ∈ mask, source q = normal row := by
  induction history with
  | seed member => exact seedWitness _ member
  | add _ _ left right =>
      obtain ⟨q, hq, hsource⟩ := left
      obtain ⟨q', hq', hsource'⟩ := right
      exact ⟨q+q', mask.add_mem hq hq', by simp only [map_add, hsource, hsource']⟩
  | smul a _ result =>
      obtain ⟨q, hq, hsource⟩ := result
      exact ⟨a • q, mask.smul_mem a hq, by simp only [map_smul, hsource]⟩
  | mul j fits _ result =>
      obtain ⟨q, hq, hsource⟩ := result
      exact ⟨update j q, legalStep j _ q fits hq hsource⟩

end TrackedWitnesses

/-! ## Section 6. A short ideal element with no masked witness -/

section Readouts

open Polynomial

/-- The top Lagrange coefficient functional on the `n+1` nodes in one tested
coordinate returns the coefficient of degree `n`. -/
theorem lagrangeTopRead {F I : Type*} [Field F] [DecidableEq I]
    (nodes : Finset I) (labels : I → F) (distinct : Set.InjOn labels nodes)
    (q : F[X]) (fits : q.natDegree < nodes.card) :
    (∑ i ∈ nodes, q.eval (labels i) / ∏ j ∈ nodes.erase i, (labels i-labels j)) =
      q.coeff (nodes.card-1) := by
  have degree : q.degree < (nodes.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr fits)
  exact (Lagrange.coeff_eq_sum distinct degree).symm

/-- The tensor of the top Lagrange coefficient functionals on `K+1` tested
coordinates kills every masked monomial because one exponent is below `H ≤ n`. -/
theorem tensorReadKillsMask {F I : Type*} [CommRing F] [Fintype I]
    (checked : Finset I) (read : I → ℕ → F) (exponent : I → ℕ) {H n K : ℕ}
    (enoughAxes : K < checked.card) (cutoff : H ≤ n)
    (masked : (largeAxes H exponent).card ≤ K)
    (top : ∀ i ∈ checked, ∀ a < n, read i a = 0) :
    (∏ i ∈ checked, read i (exponent i)) = 0 := by
  have missing : ∃ i ∈ checked, exponent i < n := by
    by_contra! absent
    have included : checked ⊆ largeAxes H exponent := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cutoff.trans (absent i hi)⟩
    exact (not_le_of_gt enoughAxes) ((Finset.card_le_card included).trans masked)
  obtain ⟨i, hi, low⟩ := missing
  exact Finset.prod_eq_zero hi (top i hi (exponent i) low)

/-- The cleared determinant in Lemma 5 is nonzero if it is nonzero after
specialization. The paper constructs the specialization. -/
theorem detNonzeroOfSpecialization {R F I : Type*} [CommRing R] [CommRing F]
    [Fintype I] [DecidableEq I] (specialize : R →+* F) (M : Matrix I I R)
    (specialized : (specialize.mapMatrix M).det ≠ 0) : M.det ≠ 0 := by
  intro zero
  apply specialized
  rw [← specialize.map_det, zero, map_zero]

/-- The degree of the cleared determinant in Lemma 5 is at most `b₀` times
the bound on the degree of an entry. -/
theorem detDegreeBound {F I V : Type*} [CommRing F] [Fintype I] [DecidableEq I]
    (M : Matrix I I (MvPolynomial V F)) (B : ℕ)
    (entries : ∀ i j, (M i j).totalDegree ≤ B) :
    M.det.totalDegree ≤ Fintype.card I * B := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro permutation _
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    (∑ i, (M (permutation i) i).totalDegree) ≤ ∑ _i : I, B :=
      Finset.sum_le_sum fun i _ => entries (permutation i) i
    _ = Fintype.card I * B := by simp

end Readouts

/-- The counting form of Markov's inequality used after Lemma 6 to bound
the probability that the solution projection has more than `u` labels. -/
theorem markovCount {Ω : Type*} [Fintype Ω] (score : Ω → ℕ) (cutoff : ℕ) :
    cutoff * (Finset.univ.filter fun point => cutoff ≤ score point).card ≤
      ∑ point, score point := by
  let bad := Finset.univ.filter fun point => cutoff ≤ score point
  calc
    cutoff * bad.card = ∑ _point ∈ bad, cutoff := by simp [Nat.mul_comm]
    _ ≤ ∑ point ∈ bad, score point := Finset.sum_le_sum fun _ member =>
      (Finset.mem_filter.mp member).2
    _ ≤ ∑ point, score point := Finset.sum_le_sum_of_subset (Finset.subset_univ bad)

section Exclusion

variable {F R W A J : Type*} [Field F]
  [AddCommGroup R] [Module F R] [AddCommGroup W] [Module F W]
  [AddCommGroup A] [Module F A]

/-- The conclusion of Section 6. If the readout matrix is invertible, a
derivation of `R_a` would give a masked witness and force the coefficient
vector of `a` to be zero. -/
theorem notDerivableOfReadouts {seeds : Set R} {legal : J → R → Prop}
    {multiply : J → R →ₗ[F] R} (normal : R →ₗ[F] A) (source : W →ₗ[F] A)
    (mask : Submodule F W) (update : J → W →ₗ[F] W)
    (seedWitness : ∀ row ∈ seeds, ∃ q ∈ mask, source q = normal row)
    (legalStep : ∀ j row q, legal j row → q ∈ mask → source q = normal row →
      update j q ∈ mask ∧ source (update j q) = normal (multiply j row))
    {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I F) (guard : M.det ≠ 0)
    (coefficients : I → F) (nonzero : coefficients ≠ 0) (row : R)
    (reads : ∀ q ∈ mask, source q = normal row → M *ᵥ coefficients = 0) :
    ¬ Derivable seeds legal multiply row := by
  intro history
  obtain ⟨q, hq, hsource⟩ := trackedWitness normal source mask update seedWitness legalStep history
  exact nonzero (Matrix.eq_zero_of_mulVec_eq_zero guard (reads q hq hsource))

end Exclusion

end SemaevLastFall
