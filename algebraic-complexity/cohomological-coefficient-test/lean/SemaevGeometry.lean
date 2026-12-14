module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Algebraic steps in the Semaev coefficient test

An exact coefficient pairing for monic grid reduction and the normalized
trace retraction for a finite free algebra. These lemmas address algebraic
steps of Lemma 3. They do not include the vanishing on abelian varieties.
-/

@[expose] public section

namespace SemaevGeometry

open Polynomial

section GridPairing

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- The grid pairing `τ(pq)`, with `τ` the top coefficient of the monic remainder. -/
noncomputable def gridPair (g p q : R[X]) : R :=
  ((p * q) %ₘ g).coeff (g.natDegree - 1)

/-- Replacing either input by its normal representative does not change the pairing. -/
theorem gridPair_modByMonic_left (g p q : R[X]) (hg : g.Monic) :
    gridPair g (p %ₘ g) q = gridPair g p q := by
  have hidem : (p %ₘ g) %ₘ g = p %ₘ g :=
    (modByMonic_eq_self_iff hg).2 (degree_modByMonic_lt p hg)
  unfold gridPair
  rw [mul_modByMonic (p %ₘ g) q, hidem, ← mul_modByMonic p q]

/-- The monic remainder does not affect the pair at a degree strictly below `deg g`. -/
private theorem gridPair_X_pow_of_fit (g p : R[X]) (hg : g.Monic) {j : ℕ}
    (hfit : p.natDegree + j < g.natDegree) :
    gridPair g p (X ^ j) = (p * X ^ j).coeff (g.natDegree - 1) := by
  unfold gridPair
  rw [(modByMonic_eq_self_iff hg).2 (degree_lt_degree <|
    lt_of_le_of_lt (natDegree_mul_le_of_le le_rfl (natDegree_X_pow_le j)) hfit)]

/-- The moments `τ(pX^j)` at `j < deg g - H` read precisely the coefficients of
the normal polynomial `p` in the interval from `H` to `deg g - 1`. -/
theorem gridPair_vanishes_iff_highCoeffs (g p : R[X]) (hg : g.Monic)
    (hp : p.natDegree < g.natDegree) {H : ℕ} (hH : H < g.natDegree) :
    (∀ j < g.natDegree - H, gridPair g p (X ^ j) = 0) ↔
      ∀ i, H ≤ i → p.coeff i = 0 := by
  by_cases hp₀ : p = 0
  · simp [hp₀, gridPair, zero_modByMonic]
  constructor
  · intro hm i hi
    by_contra hnonzero
    have hi' : i ≤ p.natDegree := le_natDegree_of_ne_zero hnonzero
    let j := g.natDegree - 1 - p.natDegree
    have hsum : p.natDegree + j = g.natDegree - 1 := by dsimp [j]; omega
    have hj : j < g.natDegree - H := by dsimp [j]; omega
    have hfit : p.natDegree + j < g.natDegree := by omega
    have htop := hm j hj
    rw [gridPair_X_pow_of_fit g p hg hfit, ← hsum, coeff_mul_X_pow, ← leadingCoeff] at htop
    exact hp₀ (leadingCoeff_eq_zero.mp htop)
  · intro hc j hj
    have hdeg : p.natDegree < H := by
      by_contra h
      exact hp₀ (leadingCoeff_eq_zero.mp (hc _ (by omega)))
    have hfit : p.natDegree + j < g.natDegree := by omega
    rw [gridPair_X_pow_of_fit g p hg hfit]
    apply coeff_eq_zero_of_natDegree_lt
    have h := natDegree_mul_le_of_le (R := R) (p := p) (q := X ^ j) le_rfl
      (natDegree_X_pow_le j)
    omega

/-- Multiplication by the source and dual multiplication under the grid pairing
have exactly the same readouts. The polynomial inside the right pairing is
unreduced and has degree at most `w + d - 1` when `j < w`. -/
theorem coefficientTest_vanishes_iff_dualReads (g q F : R[X]) (hg : g.Monic)
    {H : ℕ} (hH : H < g.natDegree) :
    (∀ i, H ≤ i → ((q * F) %ₘ g).coeff i = 0) ↔
      ∀ j < g.natDegree - H, gridPair g q (F * X ^ j) = 0 := by
  have hg₁ : g ≠ 1 := by
    intro h
    simp [h] at hH
  rw [← gridPair_vanishes_iff_highCoeffs g ((q * F) %ₘ g) hg
    (natDegree_modByMonic_lt _ hg hg₁) hH]
  have hm (j : ℕ) : gridPair g ((q * F) %ₘ g) (X ^ j) = gridPair g q (F * X ^ j) := by
    rw [gridPair_modByMonic_left g (q * F) (X ^ j) hg, gridPair, gridPair, mul_assoc]
  simp only [hm]

omit [Nontrivial R] in
theorem dualMultiplierDegree (F : R[X]) {d w j : ℕ} (hF : F.natDegree ≤ d) (hj : j < w) :
    (F * X ^ j).natDegree < w + d := by
  have h := natDegree_mul_le_of_le (q := X ^ j) hF (natDegree_X_pow_le j)
  omega

/-- In the unwrapped part of the grid pairing, the only nonzero entry is the
antidiagonal at `a + j = deg g - 1`. -/
theorem monomial_gridPair (g : R[X]) (hg : g.Monic) (a j : ℕ)
    (hfit : a + j < g.natDegree) :
    gridPair g (X ^ a) (X ^ j) = if g.natDegree - 1 = a + j then 1 else 0 := by
  have hm : (X ^ a : R[X]).natDegree + j < g.natDegree := by simpa using hfit
  rw [gridPair_X_pow_of_fit g _ hg hm, ← pow_add, coeff_X_pow]

open scoped BigOperators

/-- The scalar linear map induced by the grid pairing in its first argument. -/
noncomputable def gridPairAgainst (g q : R[X]) : R[X] →ₗ[R] R where
  toFun p := gridPair g p q
  map_add' p p' := by simp only [gridPair, add_mul, add_modByMonic, coeff_add]
  map_smul' c p := by
    simp only [gridPair, smul_mul_assoc, smul_modByMonic, RingHom.id_apply]
    rw [Polynomial.smul_eq_C_mul, coeff_C_mul, smul_eq_mul]

omit [Nontrivial R] in
private theorem gridPair_eq_sum (g p q : R[X]) (hp : p.natDegree < g.natDegree) :
    gridPair g p q = ∑ a : Fin g.natDegree, p.coeff a * gridPair g (X ^ (a : ℕ)) q := by
  have expansion : p = ∑ a : Fin g.natDegree, C (p.coeff a) * X ^ (a : ℕ) := by
    have hConversion := Fin.sum_univ_eq_sum_range
      (fun a : ℕ => C (p.coeff a) * X ^ a) g.natDegree
    exact (p.as_sum_range_C_mul_X_pow' hp).trans hConversion.symm
  change gridPairAgainst g q p = _
  nth_rw 1 [expansion]
  simp only [map_sum, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Tensor product of the tested one-axis grid moments, applied to a full
coefficient array indexed by normal angular exponents. The coefficient ring
can be an exterior polynomial ring. -/
noncomputable def rectangleMoment (g : R[X]) (coeffs : (I → Fin g.natDegree) → R)
    (j : I → ℕ) : R :=
  ∑ a, coeffs a * ∏ i, gridPair g (X ^ (a i).val) (X ^ j i)

/-- The tensor of the moments reads exactly the simultaneous high box. The
proof distinguishes a nonzero coefficient of maximal exponent sum and pairs
it against the complementary monomial. -/
theorem rectangleMoment_vanishes_iff (g : R[X]) (hg : g.Monic)
    (coeffs : (I → Fin g.natDegree) → R) {H : ℕ} (hH : H < g.natDegree) :
    (∀ j : I → ℕ, (∀ i, j i < g.natDegree - H) → rectangleMoment g coeffs j = 0) ↔
      ∀ a : I → Fin g.natDegree, (∀ i, H ≤ (a i).val) → coeffs a = 0 := by
  classical
  constructor
  · intro hm a ha
    by_contra hne
    let active := Finset.univ.filter (fun b : I → Fin g.natDegree =>
      coeffs b ≠ 0 ∧ ∀ i, H ≤ (b i).val)
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image active
      (fun b => ∑ i, (b i).val) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ha⟩⟩
    obtain ⟨hc₀, hcH⟩ := (Finset.mem_filter.mp hc).2
    let j (i : I) := g.natDegree - 1 - (c i).val
    have hread := hm j (fun i => by have := hcH i; dsimp [j]; omega)
    have hcancel (b : I → Fin g.natDegree) (hbc : b ≠ c) :
        coeffs b * (∏ i, gridPair g (X ^ (b i).val) (X ^ j i)) = 0 := by
      by_cases hb₀ : coeffs b = 0
      · rw [hb₀, zero_mul]
      have hlow : ∃ i, (b i).val < (c i).val := by
        by_contra! hge
        have hbH : ∀ i, H ≤ (b i).val := fun i => (hcH i).trans (hge i)
        have hsum := hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀, hbH⟩)
        have hstrict : ∃ i, (c i).val < (b i).val := by
          by_contra! hn
          apply hbc
          funext i
          exact Fin.ext ((hn i).antisymm (hge i))
        obtain ⟨i, hi⟩ := hstrict
        exact (not_lt_of_ge hsum) <| Finset.sum_lt_sum (fun i _ => hge i)
          ⟨i, Finset.mem_univ _, hi⟩
      obtain ⟨i, hi⟩ := hlow
      have hci := (c i).isLt
      have hfit : (b i).val + j i < g.natDegree := by dsimp [j]; omega
      have hmiss : g.natDegree - 1 ≠ (b i).val + j i := by dsimp [j]; omega
      have hzero : gridPair g (X ^ (b i).val) (X ^ j i) = 0 := by
        simp [monomial_gridPair g hg _ _ hfit, hmiss]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
    have hon (i : I) : gridPair g (X ^ (c i).val) (X ^ j i) = 1 := by
      have hi := (c i).isLt
      have hfit : (c i).val + j i < g.natDegree := by dsimp [j]; omega
      have hhit : g.natDegree - 1 = (c i).val + j i := by dsimp [j]; omega
      simp [monomial_gridPair g hg _ _ hfit, hhit]
    unfold rectangleMoment at hread
    rw [Finset.sum_eq_single c (fun b _ => hcancel b) (fun hn => (hn (Finset.mem_univ _)).elim)]
      at hread
    exact hc₀ (by simpa only [hon, Finset.prod_const_one, mul_one] using hread)
  · intro hc j hj
    unfold rectangleMoment
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : ∀ i, H ≤ (a i).val
    · rw [hc a ha, zero_mul]
    push Not at ha
    obtain ⟨i, hi⟩ := ha
    have hfit : (a i).val + j i < g.natDegree := by have := hj i; omega
    have hmiss : g.natDegree - 1 ≠ (a i).val + j i := by have := hj i; omega
    have hzero : gridPair g (X ^ (a i).val) (X ^ j i) = 0 := by
      simp [monomial_gridPair g hg _ _ hfit, hmiss]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]

/-- Simultaneously reduce a finite monomial expansion on the tested axes.
The coefficient ring `R` can itself be the polynomial ring on the exterior
axes, so no exterior coefficient is discarded. -/
noncomputable def angularRemainderCoeffs {L : Type*} (g : R[X])
    (terms : Finset L) (exponent : L → I → ℕ) (coeff : L → R)
    (a : I → Fin g.natDegree) : R :=
  ∑ l ∈ terms, coeff l * ∏ i, ((X ^ exponent l i) %ₘ g).coeff (a i).val

/-- Tensor pairing after simultaneous grid reduction equals pairing the
unreduced terms. The normalization affects neither the source nor the test
monomial in any angular factor. -/
theorem rectangleMoment_angularRemainderCoeffs {L : Type*} (g : R[X]) (hg : g.Monic)
    (hg₁ : g ≠ 1) (terms : Finset L) (exponent : L → I → ℕ) (coeff : L → R) (j : I → ℕ) :
    rectangleMoment g (angularRemainderCoeffs g terms exponent coeff) j =
      ∑ l ∈ terms, coeff l * ∏ i, gridPair g (X ^ exponent l i) (X ^ j i) := by
  classical
  unfold rectangleMoment angularRemainderCoeffs
  simp_rw [Finset.sum_mul, mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.mul_sum]
  congr 1
  let contribution (i : I) (a : Fin g.natDegree) :=
    ((X ^ exponent l i) %ₘ g).coeff (a : ℕ) * gridPair g (X ^ (a : ℕ)) (X ^ j i)
  change (∑ a : I → Fin g.natDegree, ∏ i, contribution i (a i)) = _
  calc
    _ = ∏ i, ∑ a, contribution i a := (Fintype.prod_sum contribution).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      dsimp [contribution]
      rw [← gridPair_eq_sum g _ _ (natDegree_modByMonic_lt _ hg hg₁),
        gridPair_modByMonic_left _ _ _ hg]

/-- Exact multiaxis dual read for the product of a finite multiplier and source
expansion. The individual exponents of the tested monomial can be joined to
the source by ordinary addition before any grid reduction. -/
theorem rectangularCoefficientTest_iff_dualReads {P Q : Type*} (g : R[X]) (hg : g.Monic)
    (input : Finset P) (source : Finset Q) (u : P → I → ℕ) (v : Q → I → ℕ)
    (a : P → R) (b : Q → R) {H : ℕ} (hH : H < g.natDegree) :
    (∀ i : I → Fin g.natDegree, (∀ t, H ≤ (i t).val) →
      angularRemainderCoeffs g (input ×ˢ source) (fun pq t => u pq.1 t + v pq.2 t)
        (fun pq => a pq.1 * b pq.2) i = 0) ↔
    ∀ j : I → ℕ, (∀ t, j t < g.natDegree - H) →
      ∑ pq ∈ (input ×ˢ source), a pq.1 * b pq.2 *
        ∏ t, gridPair g (X ^ u pq.1 t) (X ^ (v pq.2 t + j t)) = 0 := by
  have hg₁ : g ≠ 1 := by
    intro h
    simp [h] at hH
  rw [← rectangleMoment_vanishes_iff g hg _ hH]
  simp only [rectangleMoment_angularRemainderCoeffs g hg hg₁]
  simp only [pow_add, gridPair, mul_assoc]

end GridPairing

section NormalizedTrace

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι]

/-- Trace divided by an invertible rank retracts the scalar inclusion.
The base ring can be nonreduced. -/
theorem trace_split_unit (basis : Module.Basis ι R S) (rankUnit : Rˣ)
    (rank_eq : (rankUnit : R) = (Fintype.card ι : R)) :
    (((↑(rankUnit⁻¹) : R) • Algebra.trace R S).comp (Algebra.linearMap R S)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro a
  change (↑(rankUnit⁻¹) : R) * Algebra.trace R S (algebraMap R S a) = a
  rw [Algebra.trace_algebraMap_of_basis basis, nsmul_eq_mul, ← rank_eq, ← mul_assoc]
  simp

end NormalizedTrace

section AbscissaTrace

open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The scalar inclusion of a finite rank-`n` free algebra is split after
arbitrary scalar extension when `n` is a unit. The extension need not be flat. -/
theorem baseChange_trace_split_unit {ι : Type*} [Fintype ι] (basis : Module.Basis ι R S)
    (rankUnit : Rˣ) (rank_eq : (rankUnit : R) = (Fintype.card ι : R))
    (A : Type*) [CommRing A] [Algebra R A] :
    (((algebraMap R A (↑(rankUnit⁻¹) : R)) • Algebra.trace A (A ⊗[R] S)).comp
      (Algebra.linearMap A (A ⊗[R] S))) = LinearMap.id := by
  let rankA := Units.map (algebraMap R A).toMonoidHom rankUnit
  have rankA_eq : (rankA : A) = (Fintype.card ι : A) := by
    change algebraMap R A (↑rankUnit : R) = _
    rw [rank_eq, map_natCast]
  exact trace_split_unit (Algebra.TensorProduct.basis A basis) rankA rankA_eq

/-- The affine chart of the degree-two abscissa cover with equation `Y²=c`,
where for a short Weierstrass equation `c = X³ + aX + b` in the base ring. -/
abbrev AbscissaChart (c : R) := AdjoinRoot (X ^ 2 - C c)

/-- The degree-two abscissa chart is finite free on `1,Y`, including over
nonreduced base rings. -/
noncomputable def abscissaBasis [Nontrivial R] (c : R) :
    Module.Basis (Fin 2) R (AbscissaChart c) :=
  (AdjoinRoot.powerBasisAux' (monic_X_pow_sub_C c (by decide : (2 : ℕ) ≠ 0))).reindex
    (finCongr (by rw [natDegree_sub_C, natDegree_X_pow]))

/-- The actual normalized trace splitting for the affine abscissa chart after
arbitrary scalar extension, including restriction to a nonreduced divisor. -/
theorem abscissa_trace_split [Nontrivial R] (c : R) (two : Rˣ) (hTwo : (two : R) = 2)
    (A : Type*) [CommRing A] [Algebra R A] :
    (((algebraMap R A (↑(two⁻¹) : R)) • Algebra.trace A (A ⊗[R] AbscissaChart c)).comp
      (Algebra.linearMap A (A ⊗[R] AbscissaChart c))) = LinearMap.id := by
  apply baseChange_trace_split_unit (abscissaBasis c) two _ A
  simpa using hTwo

/-- On the overlap of the two abscissa charts, `z = 1/x` and `v = z²y`
give the equation `v² = z + az³ + bz⁴` of the chart containing infinity. -/
theorem abscissa_reciprocal_chart (a b y : R) (x : Rˣ)
    (hy : y ^ 2 = (x : R) ^ 3 + a * (x : R) + b) :
    ((((↑(x⁻¹) : R) ^ 2) * y) ^ 2) =
      (↑(x⁻¹) : R) + a * (↑(x⁻¹) : R) ^ 3 + b * (↑(x⁻¹) : R) ^ 4 := by
  let z : R := ↑(x⁻¹)
  have hzx : z * (x : R) = 1 := by simp [z]
  change (z ^ 2 * y) ^ 2 = z + a * z ^ 3 + b * z ^ 4
  calc
    (z ^ 2 * y) ^ 2 = z ^ 4 * y ^ 2 := by ring
    _ = z * (z * (x : R)) ^ 3 + a * z ^ 3 * (z * (x : R)) + b * z ^ 4 := by
      rw [hy]
      ring
    _ = _ := by simp [hzx]

/-- The plane cubic chart `Y ≠ 0` written in the coordinates `x = X/Y`
and `z = Z/Y`. Localize at `U = 1 - A*x*z - B*z²`, which is `1` at
infinity. The formulas give the quadratic abscissa chart and recover the
original plane coordinates on the reciprocal open. -/
theorem planeInfinity_toAbscissa (A B x z : R) (u : Rˣ)
    (hu : (u : R) = 1 - A * x * z - B * z ^ 2)
    (hz : z = x ^ 3 + A * x * z ^ 2 + B * z ^ 3) :
    let U : R := ↑(u⁻¹)
    let s := x ^ 2 * U
    let v := x * U
    1 + A * s ^ 2 + B * s ^ 3 = U ∧
      v ^ 2 = s + A * s ^ 3 + B * s ^ 4 ∧
      v * (u : R) = x ∧ v ^ 3 * (u : R) ^ 2 = z := by
  dsimp only
  set U : R := ↑(u⁻¹)
  have huU : (u : R) * U = 1 := by simp [U]
  have hUu : U * (u : R) = 1 := by rw [mul_comm, huU]
  have huz : (u : R) * z = x ^ 3 := by
    rw [hu]
    calc
      _ = z - (A * x * z ^ 2 + B * z ^ 3) := by ring
      _ = _ := by rw [sub_eq_iff_eq_add]; simpa [add_assoc] using hz
  have hzU : z = x ^ 3 * U := by
    rw [← huz]
    calc
      z = z * ((u : R) * U) := by rw [huU, mul_one]
      _ = _ := by ring
  have hW : 1 + A * (x ^ 2 * U) ^ 2 + B * (x ^ 2 * U) ^ 3 = U := by
    calc
      _ = ((u : R) + A * x * z + B * z ^ 2) * U := by
        rw [add_mul, add_mul, huU, hzU]
        ring
      _ = U := by
        have h : (u : R) + A * x * z + B * z ^ 2 = 1 := by rw [hu]; ring
        rw [h, one_mul]
  refine ⟨hW, ?_, ?_, ?_⟩
  · calc
      (x * U) ^ 2 = (x ^ 2 * U) * U := by ring
      _ = _ := by nth_rw 2 [← hW]; ring
  · calc
      x * U * (u : R) = x * (U * (u : R)) := by ring
      _ = x := by rw [hUu, mul_one]
  · calc
      (x * U) ^ 3 * (u : R) ^ 2 = x ^ 3 * U * (U * (u : R)) ^ 2 := by ring
      _ = z := by rw [hUu, one_pow, mul_one, ← hzU]

/-- The inverse infinity-chart formulas. Localizing the quadratic chart at
`W = 1 + A*s² + B*s³` contains the point at infinity. Setting `X/Y = v/W`
and `Z/Y = v³/W²` recovers the plane cubic and the original abscissa coordinates. -/
theorem abscissaInfinity_toPlane (A B s v : R) (w : Rˣ)
    (hw : (w : R) = 1 + A * s ^ 2 + B * s ^ 3)
    (hv : v ^ 2 = s + A * s ^ 3 + B * s ^ 4) :
    let W : R := ↑(w⁻¹)
    let x := v * W
    let z := v ^ 3 * W ^ 2
    1 - A * x * z - B * z ^ 2 = W ∧
      z = x ^ 3 + A * x * z ^ 2 + B * z ^ 3 ∧
      x ^ 2 * (w : R) = s ∧ x * (w : R) = v := by
  dsimp only
  set W : R := ↑(w⁻¹)
  have hwW : (w : R) * W = 1 := by simp [W]
  have hWw : W * (w : R) = 1 := by rw [mul_comm, hwW]
  have hsv : v ^ 2 = s * (w : R) := by rw [hv, hw]; ring
  have hxz : (v * W) * (v ^ 3 * W ^ 2) = s ^ 2 * W := by
    calc
      _ = (v ^ 2) ^ 2 * W ^ 3 := by ring
      _ = s ^ 2 * W * ((w : R) * W) ^ 2 := by rw [hsv]; ring
      _ = _ := by rw [hwW, one_pow, mul_one]
  have hzz : (v ^ 3 * W ^ 2) ^ 2 = s ^ 3 * W := by
    calc
      _ = (v ^ 2) ^ 3 * W ^ 4 := by ring
      _ = s ^ 3 * W * ((w : R) * W) ^ 3 := by rw [hsv]; ring
      _ = _ := by rw [hwW, one_pow, mul_one]
  have hU : 1 - A * (v * W) * (v ^ 3 * W ^ 2) - B * (v ^ 3 * W ^ 2) ^ 2 = W := by
    rw [mul_assoc, hxz, hzz]
    calc
      _ = ((w : R) - A * s ^ 2 - B * s ^ 3) * W := by rw [sub_mul, sub_mul, hwW]; ring
      _ = W := by
        have h : (w : R) - A * s ^ 2 - B * s ^ 3 = 1 := by rw [hw]; ring
        rw [h, one_mul]
  refine ⟨hU, ?_, ?_, ?_⟩
  · let x := v * W
    let z := v ^ 3 * W ^ 2
    change z = x ^ 3 + A * x * z ^ 2 + B * z ^ 3
    have h : z * (1 - A * x * z - B * z ^ 2) = x ^ 3 := by
      dsimp [z, x]
      rw [hU]
      ring
    calc
      z = z * (1 - A * x * z - B * z ^ 2) + A * x * z ^ 2 + B * z ^ 3 := by ring
      _ = _ := by rw [h]
  · calc
      (v * W) ^ 2 * (w : R) = v ^ 2 * W * (W * (w : R)) := by ring
      _ = s := by rw [hWw, mul_one, hsv, mul_assoc, hwW, mul_one]
  · calc
      v * W * (w : R) = v * (W * (w : R)) := by ring
      _ = v := by rw [hWw, mul_one]

end AbscissaTrace

section ExteriorDifferenceFibres

open scoped BigOperators

variable (G : Type*) [AddCommGroup G]

/-- The sum divisor on group-valued points. There are `k+1` tested coordinates.
The `m+1` exterior coordinates are written as the distinguished last one
followed by the remaining `m`. -/
def FixedSumPoints (k m : ℕ) (t : G) :=
  {x : (Fin (k+1) → G) × G × (Fin m → G) //
    (∑ i, x.1 i) + (x.2.1 + ∑ j, x.2.2 j) = t}

variable {G} {k m : ℕ} {t : G}

/-- The base projection in the paper subtracts the distinguished exterior
coordinate from every other exterior coordinate. -/
def exteriorDifference (x : FixedSumPoints G k m t) : Fin m → G :=
  fun j => x.1.2.2 j - x.1.2.1

/-- The paper's full product decomposition over the exterior-difference base.
On a fibre, the free coordinates are the tested tail and the distinguished
exterior coordinate. The first tested coordinate is recovered from the sum. -/
def exteriorDifferenceEquiv : FixedSumPoints G k m t ≃ (Fin m → G) × ((Fin k → G) × G) where
  toFun x := (exteriorDifference x, (fun i => x.1.1 i.succ, x.1.2.1))
  invFun z := by
    let q := z.2.2
    let ext : Fin m → G := fun j => z.1 j + q
    let p₀ := t - (∑ i, z.2.1 i) - (q + ∑ j, ext j)
    refine ⟨(Fin.cons p₀ z.2.1, q, ext), ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    dsimp only [p₀]
    abel
  left_inv x := by
    rcases x with ⟨⟨p, q, ext⟩, hx⟩
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, exteriorDifference, sub_add_cancel]
        rw [Fin.sum_univ_succ] at hx
        rw [← hx]
        abel
      · rfl
    · refine Prod.ext ?_ ?_
      · rfl
      · funext j
        exact sub_add_cancel _ _
  right_inv z := by
    rcases z with ⟨base, tail, last⟩
    refine Prod.ext ?_ ?_
    · funext j
      exact add_sub_cancel_right _ _
    · rfl

/-- Setting the free tested tail and the final exterior coordinate to zero
gives the section used in the paper. -/
def exteriorDifferenceSection (t : G) (base : Fin m → G) : FixedSumPoints G k m t :=
  exteriorDifferenceEquiv.symm (base, 0, 0)

theorem exteriorDifference_section (t : G) (base : Fin m → G) :
    exteriorDifference (exteriorDifferenceSection (k := k) t base) = base := by
  exact congrArg Prod.fst (exteriorDifferenceEquiv.apply_symm_apply (base, 0, 0))

/-- The section has the exterior values specified by the base, with only the
first tested coordinate available to enforce the fixed sum. -/
theorem exteriorDifferenceSection_coordinates (t : G) (base : Fin m → G) :
    let x := (exteriorDifferenceSection (k := k) t base).1
    x.1 0 = t - (∑ j, base j) ∧
      (∀ i : Fin k, x.1 i.succ = 0) ∧ x.2.1 = 0 ∧ x.2.2 = base := by
  let first := t - (∑ _i : Fin k, (0 : G)) - ((0 : G) + ∑ j, (base j + 0))
  let tested : Fin (k+1) → G := Fin.cons first (0 : Fin k → G)
  change tested 0 = t - (∑ j, base j) ∧ (∀ i : Fin k, tested i.succ = 0) ∧
    (0 : G) = 0 ∧ (fun j => base j + 0) = base
  simp [tested, first]

/-- Every fibre of the exterior-difference projection is a product of the
tested tail and one free exterior coordinate. -/
def exteriorDifferenceFibreEquiv (base : Fin m → G) :
    {x : FixedSumPoints G k m t // exteriorDifference x = base} ≃ (Fin k → G) × G where
  toFun x := (exteriorDifferenceEquiv x.1).2
  invFun fibre := ⟨exteriorDifferenceEquiv.symm (base, fibre),
    congrArg Prod.fst (exteriorDifferenceEquiv.apply_symm_apply (base, fibre))⟩
  left_inv x := by
    apply Subtype.ext
    change exteriorDifferenceEquiv.symm (base, (exteriorDifferenceEquiv x.1).2) = x.1
    rw [show (base, (exteriorDifferenceEquiv x.1).2) = exteriorDifferenceEquiv x.1 from
      Prod.ext x.2.symm rfl]
    exact exteriorDifferenceEquiv.symm_apply_apply x.1
  right_inv fibre := congrArg Prod.snd (exteriorDifferenceEquiv.apply_symm_apply (base, fibre))

/-- The kernel of the exterior-difference projection in the zero-sum divisor
has one shared exterior coordinate. -/
def DiagonalExteriorFibre (G : Type*) [AddCommGroup G] (k m : ℕ) :=
  {x : (Fin (k+1) → G) × G // (∑ i, x.1 i) + (m+1) • x.2 = 0}

/-- On the zero fibre the exterior points all equal the distinguished one.
The equivalence explicitly identifies this kernel with its diagonal model. -/
def exteriorDifferenceZeroEquiv :
    {x : FixedSumPoints G k m 0 // exteriorDifference x = 0} ≃ DiagonalExteriorFibre G k m where
  toFun x := by
    refine ⟨(x.1.1.1, x.1.1.2.1), ?_⟩
    have hext (j : Fin m) : x.1.1.2.2 j = x.1.1.2.1 :=
      sub_eq_zero.mp (congrFun x.2 j)
    have h := x.1.2
    simp only [hext, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
    simpa only [succ_nsmul, add_comm (m • x.1.1.2.1)] using h
  invFun x := by
    refine ⟨⟨(x.1.1, x.1.2, fun _ => x.1.2), ?_⟩, ?_⟩
    · have h := x.2
      simpa only [succ_nsmul, add_comm (m • x.1.2), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin] using h
    · funext j
      exact sub_self _
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    exact (sub_eq_zero.mp (congrFun x.2 j)).symm
  right_inv x := by
    apply Subtype.ext
    rfl

/-- The coordinate map to the kernel used in the paper. It multiplies each
tested point by the number of exterior coordinates, and sets their common
value to minus the unscaled tested sum. -/
def diagonalExteriorCover (u : Fin (k+1) → G) : DiagonalExteriorFibre G k m := by
  refine ⟨(fun i => (m+1) • u i, -∑ i, u i), ?_⟩
  rw [← Finset.smul_sum, smul_neg, add_neg_cancel]

/-- If multiplication by the number of exterior coordinates is surjective,
the paper's map to the kernel is surjective on group-valued points. Adjust
one tested lift by torsion to impose the required common exterior point. -/
theorem diagonalExteriorCover_surjective
    (hdiv : Function.Surjective (fun q : G => (m+1) • q)) :
    Function.Surjective (diagonalExteriorCover (G := G) (k := k) (m := m)) := by
  intro y
  rcases y with ⟨⟨p, q⟩, hy⟩
  choose u hu using fun i => hdiv (p i)
  let error := -q - ∑ i, u i
  have herror : (m+1) • error = 0 := by
    dsimp [error]
    rw [nsmul_sub, smul_neg, Finset.smul_sum]
    simp_rw [hu]
    calc
      _ = -((∑ i, p i) + (m+1) • q) := by abel
      _ = 0 := by rw [hy, neg_zero]
  let adjusted : Fin (k+1) → G := Fin.cons (u 0 + error) (fun i => u i.succ)
  refine ⟨adjusted, ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (m+1) • adjusted 0 = p 0
      simp only [adjusted, Fin.cons_zero, nsmul_add, hu, herror, add_zero]
    · exact hu _
  · have hsum : (∑ i, adjusted i) = -q := by
      calc
        (∑ i, adjusted i) = (∑ i, u i) + error := by
          simp only [Fin.sum_univ_succ, adjusted, Fin.cons_zero, Fin.cons_succ]
          abel
        _ = -q := by dsimp [error]; abel
    change -(∑ i, adjusted i) = q
    rw [hsum, neg_neg]

/-- Each fibre of the paper's map is finite whenever multiplication by the
number of exterior coordinates has finite fibres. -/
theorem diagonalExteriorCover_finite_fibre
    (hfin : ∀ a : G, {x : G | (m+1) • x = a}.Finite)
    (y : DiagonalExteriorFibre G k m) :
    {u : Fin (k+1) → G | diagonalExteriorCover u = y}.Finite := by
  refine (Set.Finite.pi' (fun i => hfin (y.1.1 i))).subset ?_
  intro u hu i
  exact congrArg (fun z : DiagonalExteriorFibre G k m => z.1.1 i) hu

end ExteriorDifferenceFibres

section PairedFibres

open scoped BigOperators

variable {G I J : Type*} [AddCommGroup G] [Fintype I] [Fintype J]

/-- In the application `k ≤ m`, pair a tested coordinate with one exterior
coordinate. On points of the fixed-sum locus, using the pair sums as base
coordinates exhibits each fibre as a free copy of `I → G`. The index `J`
ranges over the exterior coordinates with no tested partner. -/
def pairedFixedSumEquiv (t : G) :
    {x : (I → G) × (I → G) × (J → G) //
      (∑ i, x.1 i) + (∑ i, x.2.1 i) + (∑ j, x.2.2 j) = t} ≃
    (I → G) × {a : (I → G) × (J → G) // (∑ i, a.1 i) + (∑ j, a.2 j) = t} where
  toFun x := ⟨x.1.1, ⟨⟨fun i => x.1.1 i + x.1.2.1 i, x.1.2.2⟩, by
    simpa only [Finset.sum_add_distrib] using x.2⟩⟩
  invFun a := ⟨⟨a.1, fun i => a.2.1.1 i - a.1 i, a.2.1.2⟩, by
    simp only [Finset.sum_sub_distrib]
    rw [add_sub_cancel]
    exact a.2.2⟩
  left_inv x := by
    apply Subtype.ext
    simp [add_sub_cancel_left]
  right_inv a := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      simp

/-- A signed-sum twist restricts on the paired fibre to a sum with integer
coefficients `aᵢ − bᵢ` on the free coordinates, plus a base constant. -/
theorem pairedSignedSum (a b : I → ℤ) (p s : I → G) :
    (∑ i, (a i • p i + b i • (s i - p i))) =
      (∑ i, (a i - b i) • p i) + (∑ i, b i • s i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zsmul_sub, sub_zsmul]
  abel

end PairedFibres

/-- A coefficient minor built from the paired signed rows and coordinate
rows has absolute value at most `k! * 2^k`. In characteristic larger than
this number, every nonzero integer minor stays nonzero modulo the characteristic. -/
theorem signedRowMinor_abs_bound {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (entries : ∀ i j, |M i j| ≤ 2) : |M.det| ≤ (k.factorial : ℤ) * 2 ^ k := by
  classical
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i, M (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), (2 : ℤ) ^ k := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by simp
      rw [Units.smul_def, Int.zsmul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin k, (2 : ℤ) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => entries (σ i) i)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

end SemaevGeometry
