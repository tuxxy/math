module

public import SemaevSampling

/-!
# Quantitative decay of the stencil exception bounds

The integer density hypothesis supplies a quadratic exponent in the decay
of both exception bounds used by the stencil argument.
-/

@[expose] public section

namespace SemaevLastFall

/-- The number of blocks in the stencil specialization. -/
def paperStencilBlocks (r : ℕ) : ℕ := r ^ 4 + 1

/-- The number of stencil axes. -/
def paperStencilAxes (r : ℕ) : ℕ := (r - 1) / 2 + 1

/-- The number of remaining labels after reserving the blocks. -/
def paperStencilReserves (r : ℕ) : ℕ := paperGridSize r - r * paperStencilBlocks r

/-- Total degree of the cleared stencil determinant, bounded from above. -/
def paperStencilDelta (r : ℕ) : ℕ :=
  paperStencilBlocks r *
    ((paperGridSize r + 2 ^ (r - 1)) *
        (paperStencilReserves r + 1) ^ paperStencilAxes r +
      paperStencilAxes r * paperGridSize r ^ 2 + r ^ 4)

/-- The bound on the number of root tests in the stencil specialization. -/
def paperStencilRootBudget (r : ℕ) : ℕ :=
  2 ^ (r - 1) * paperStencilBlocks r *
    (paperStencilReserves r + 1) ^ paperStencilAxes r

private theorem fourSquare_le_twoPow (r : ℕ) (hr : 10 ≤ r) :
    4 * r ^ 2 ≤ (2 : ℕ) ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hmul : 3 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    calc
      4 * (r + 1) ^ 2 ≤ 2 * (4 * r ^ 2) := by nlinarith
      _ ≤ 2 * 2 ^ (r - 1) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (r + 1 - 1) := by
        rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ']

private theorem stencilDensityLower (p r C : ℕ) (hr : 0 < r) (hC : C ≤ r)
    (hrd : r ≤ (2 : ℕ) ^ (r - 1))
    (density : paperGridSize r ^ r ≤ C * r.factorial * p) :
    ((2 : ℕ) ^ (r - 1)) ^ (r - 1) ≤ p := by
  let d := (2 : ℕ) ^ (r - 1)
  have hdensity : r ^ r * d ^ r ≤ C * r.factorial * p := by
    simpa only [paperGridSize, mul_pow, d] using density
  have hscaled : C * r.factorial * p ≤ r ^ r * (d * p) := by
    calc
      C * r.factorial * p = r.factorial * (C * p) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.factorial_le_pow r)
        (Nat.mul_le_mul_right p (hC.trans hrd))
  have hsmall : d ^ r ≤ d * p :=
    Nat.le_of_mul_le_mul_left (hdensity.trans hscaled) (by positivity)
  have hpow : d ^ r = d * d ^ (r - 1) := by
    calc
      d ^ r = d ^ ((r - 1) + 1) := by congr; omega
      _ = _ := pow_succ' _ _
  rw [hpow] at hsmall
  exact Nat.le_of_mul_le_mul_left hsmall (by positivity)

/-- A common bound for the two stencil numerators, with an explicit
quadratic exponent of decay and enough room to subtract the grid size. -/
theorem paperStencilExponentialBudget (p r C : ℕ) (hr : 96 ≤ r) (hC : C ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * p) :
    ((2 : ℕ) ^ (r - 1)) ^ (r / 8) *
        (r ^ 3 * paperStencilDelta r + r ^ 3 * paperStencilRootBudget r) +
      paperGridSize r ≤ p := by
  let d := (2 : ℕ) ^ (r - 1)
  let N := paperGridSize r
  let b₀ := paperStencilBlocks r
  let ℓ := paperStencilAxes r
  let n := paperStencilReserves r
  let k := (ℓ + 1) / 2
  let e := 3 * k
  have hrp : 0 < r := by omega
  have hdp : 0 < d := by positivity
  have hquad : 4 * r ^ 2 ≤ d := fourSquare_le_twoPow r (by omega)
  have hrsq : r ≤ r ^ 2 := by
    simpa only [pow_two, Nat.mul_one] using
      Nat.mul_le_mul_left r (show 1 ≤ r by omega)
  have hrd : r + 1 ≤ d := by omega
  have hd₃ : 3 ≤ d := by omega
  have hdsq : r ^ 2 ≤ d := by omega
  have hp : d ^ (r - 1) ≤ p :=
    stencilDensityLower p r C hrp hC (by omega) density
  have hN : N = r * d := rfl
  have hNp : 0 < N := by rw [hN]; positivity
  have hNadd : N + d ≤ d ^ 2 := by
    rw [hN, ← Nat.add_one_mul, pow_two]
    exact Nat.mul_le_mul_right _ hrd
  have hN₂ : N ≤ d ^ 2 := by omega
  have hb₀ : b₀ ≤ d ^ 2 := by
    have hpos : 1 ≤ r ^ 4 := Nat.succ_le_of_lt (by positivity)
    have hdouble : r ^ 4 + 1 ≤ 2 * r ^ 4 := by omega
    calc
      b₀ = r ^ 4 + 1 := rfl
      _ ≤ 2 * r ^ 4 := hdouble
      _ ≤ (4 * r ^ 2) ^ 2 := by nlinarith
      _ ≤ d ^ 2 := Nat.pow_le_pow_left hquad 2
  have hr₄ : r ^ 4 ≤ d ^ 2 := by unfold b₀ paperStencilBlocks at hb₀; omega
  have hr₃ : r ^ 3 ≤ d ^ 2 :=
    (Nat.pow_le_pow_right hrp (by decide : 3 ≤ 4)).trans hr₄
  have hbprefix : r ^ 3 * b₀ ≤ d ^ 4 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
    exact Nat.mul_le_mul hr₃ hb₀
  have hn : n ≤ N := Nat.sub_le _ _
  have hsquare : (n + 1) ^ 2 ≤ d ^ 3 := by
    calc
      (n + 1) ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = (4 * r ^ 2) * d ^ 2 := by rw [hN]; ring
      _ ≤ d * d ^ 2 := Nat.mul_le_mul_right _ hquad
      _ = d ^ 3 := by ring
  have hceil : ℓ ≤ 2 * k := by dsimp only [k]; omega
  have he : 3 ≤ e := by dsimp only [e, k, ℓ, paperStencilAxes]; omega
  have hexponent : e + 7 + r / 8 ≤ r - 2 := by
    dsimp only [e, k, ℓ, paperStencilAxes]
    omega
  have htuples : (n + 1) ^ ℓ ≤ d ^ e := by
    calc
      (n + 1) ^ ℓ ≤ (n + 1) ^ (2 * k) :=
        Nat.pow_le_pow_right (by omega) hceil
      _ = ((n + 1) ^ 2) ^ k := pow_mul _ _ _
      _ ≤ (d ^ 3) ^ k := Nat.pow_le_pow_left hsquare _
      _ = d ^ e := (pow_mul _ _ _).symm
  have hℓ : ℓ ≤ d := by dsimp only [ℓ, paperStencilAxes]; omega
  have hNterm : ℓ * N ^ 2 ≤ d ^ (e + 2) := by
    calc
      ℓ * N ^ 2 ≤ d * (d ^ 2) ^ 2 :=
        Nat.mul_le_mul hℓ (Nat.pow_le_pow_left hN₂ _)
      _ = d ^ 5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hdp (by omega)
  have hrterm : r ^ 4 ≤ d ^ (e + 2) :=
    hr₄.trans (Nat.pow_le_pow_right hdp (by omega))
  have hmain : (N + d) * (n + 1) ^ ℓ ≤ d ^ (e + 2) := by
    calc
      (N + d) * (n + 1) ^ ℓ ≤ d ^ 2 * d ^ e := Nat.mul_le_mul hNadd htuples
      _ = d ^ (e + 2) := by rw [← pow_add, Nat.add_comm 2]
  have hsum : (N + d) * (n + 1) ^ ℓ + ℓ * N ^ 2 + r ^ 4 ≤ d ^ (e + 3) := by
    calc
      (N + d) * (n + 1) ^ ℓ + ℓ * N ^ 2 + r ^ 4 ≤ 3 * d ^ (e + 2) := by omega
      _ ≤ d * d ^ (e + 2) := Nat.mul_le_mul_right _ hd₃
      _ = _ := (pow_succ' d (e + 2)).symm
  have hδ : r ^ 3 * paperStencilDelta r ≤ d ^ (e + 7) := by
    change r ^ 3 * (b₀ * ((N + d) * (n + 1) ^ ℓ + ℓ * N ^ 2 + r ^ 4)) ≤ _
    rw [← Nat.mul_assoc]
    calc
      _ ≤ d ^ 4 * d ^ (e + 3) := Nat.mul_le_mul hbprefix hsum
      _ = d ^ (e + 7) := by rw [← pow_add]; congr 1; omega
  have hroot : r ^ 3 * paperStencilRootBudget r ≤ d ^ (e + 7) := by
    change r ^ 3 * (d * b₀ * (n + 1) ^ ℓ) ≤ _
    calc
      _ = d * (r ^ 3 * b₀) * (n + 1) ^ ℓ := by ring
      _ ≤ d * d ^ 4 * d ^ e :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d hbprefix) htuples
      _ = d ^ (e + 5) := by rw [show d * d ^ 4 = d ^ 5 by ring, ← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right hdp (by omega)
  have hshift {a : ℕ} (ha : a ≤ d ^ (e + 7)) :
      d ^ (r / 8) * a ≤ d ^ (r - 2) := by
    calc
      _ ≤ d ^ (r / 8) * d ^ (e + 7) := Nat.mul_le_mul_left _ ha
      _ = d ^ (r / 8 + (e + 7)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hdp (by omega)
  have hNg : N ≤ d ^ (r - 2) :=
    hN₂.trans (Nat.pow_le_pow_right hdp (by omega))
  have htotal := add_le_add (add_le_add (hshift hδ) (hshift hroot)) hNg
  change d ^ (r / 8) * (r ^ 3 * paperStencilDelta r +
    r ^ 3 * paperStencilRootBudget r) + N ≤ p
  rw [Nat.mul_add]
  calc
    _ ≤ 3 * d ^ (r - 2) := by omega
    _ ≤ d * d ^ (r - 2) := Nat.mul_le_mul_right _ hd₃
    _ = d ^ (r - 1) := by
      rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]
    _ ≤ p := hp

/-- Each stencil exception budget is at most the corresponding denominator
divided by the cube of the arity. -/
theorem paperStencilBudget (p r C : ℕ) (hr : 96 ≤ r) (hC : C ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * p) :
    r ^ 3 * paperStencilDelta r ≤ p - paperGridSize r + 1 ∧
      r ^ 3 * paperStencilRootBudget r ≤ p := by
  have hbig := paperStencilExponentialBudget p r C hr hC density
  have hfactor : 1 ≤ ((2 : ℕ) ^ (r - 1)) ^ (r / 8) :=
    Nat.succ_le_of_lt (by positivity)
  have hsmall := Nat.mul_le_mul_right
    (r ^ 3 * paperStencilDelta r + r ^ 3 * paperStencilRootBudget r) hfactor
  rw [Nat.one_mul] at hsmall
  omega

end SemaevLastFall
