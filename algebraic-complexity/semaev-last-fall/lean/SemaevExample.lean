module

public import SemaevLastFall
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 3.1. A Semaev instance over F₁₇

We check the inputs, the nonzero source values on the grid, the coefficient
of the normal inverse, and the five displayed identities. Each identity is
replayed in `V₇` with the literal degree of every product bounded by seven.
The leading-monomial argument excluding `1` from `V₆` is in the paper.
-/

@[expose] public section

namespace SemaevLastFallExample

open MvPolynomial SemaevLastFall

noncomputable section

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev R := MvPolynomial (Fin 2) F

def x : R := X 0
def y : R := X 1
def s : R := x + y
def v : R := x * y

-- The identity proofs account for integer coefficients modulo 17.
private theorem seventeen : (17 : R) = 0 := CharP.cast_eq_zero R 17

private theorem degreeInt (c : ℤ) : (c : R).totalDegree = 0 := by
  simpa only [map_intCast] using (MvPolynomial.totalDegree_C (σ := Fin 2) (c : F))

private theorem degreeAdd {f g : R} {D : ℕ}
    (hf : f.totalDegree ≤ D) (hg : g.totalDegree ≤ D) :
    (f + g).totalDegree ≤ D :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le hf hg)

private theorem degreeX : x.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 0).le
private theorem degreeY : y.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 1).le
private theorem degreeSCoord : s.totalDegree ≤ 1 := degreeAdd degreeX degreeY
private theorem degreeVCoord : v.totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add degreeX degreeY)

private theorem degreeMonomial (f g : R) {df dg : ℕ}
    (hf : f.totalDegree ≤ df) (hg : g.totalDegree ≤ dg)
    (a b : ℕ) (c : ℤ) {D : ℕ} (fits : a*df+b*dg≤D) :
    ((c:R) * f^a * g^b).totalDegree ≤ D := by
  have hfa : (f^a).totalDegree ≤ a*df :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hf)
  have hgb : (g^b).totalDegree ≤ b*dg :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hg)
  calc
    ((c:R) * f^a * g^b).totalDegree ≤ ((c:R) * f^a).totalDegree + (g^b).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ (a*df) + (b*dg) := by
      apply Nat.add_le_add _ hgb
      have h := MvPolynomial.totalDegree_mul (c:R) (f^a)
      rw [degreeInt, zero_add] at h
      exact h.trans hfa
    _ ≤ D := fits

/-- Evaluate monomials listed as a coefficient and two exponents. For `s,v`,
the respective weights are 1 and 2, bounding total degree in `x,y`. -/
def evalTerms (first second : R) : List (ℤ × ℕ × ℕ) → R
  | [] => 0
  | (coefficient, a, b) :: rest =>
      (coefficient : R) * first^a * second^b + evalTerms first second rest

private theorem degreeTerms (first second : R) {df ds cap : ℕ}
    (hf : first.totalDegree ≤ df) (hs : second.totalDegree ≤ ds)
    (terms : List (ℤ × ℕ × ℕ))
    (fits : terms.all (fun (_, a, b) => decide (a*df + b*ds ≤ cap)) = true) :
    (evalTerms first second terms).totalDegree ≤ cap := by
  induction terms with
  | nil => simp [evalTerms]
  | cons term rest ih =>
      obtain ⟨coefficient, a, b⟩ := term
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at fits
      exact degreeAdd (degreeMonomial first second hf hs a b coefficient fits.1) (ih fits.2)

/-! ### The source and the grid -/

def source : R :=
  evalTerms s v [(-8, 1, 0), (1, 0, 2), (-4, 0, 1), (4, 0, 0)]

private theorem degree_source : source.totalDegree ≤ 4 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

def gridX : R :=
  evalTerms x y [(1, 5, 0), (6, 4, 0), (7, 3, 0), (7, 2, 0), (13, 1, 0)]

private theorem degree_gridX : gridX.totalDegree ≤ 5 :=
  degreeTerms x y degreeX degreeY _ (by decide)

def gridY : R :=
  evalTerms x y [(1, 0, 5), (6, 0, 4), (7, 0, 3), (7, 0, 2), (13, 0, 1)]

private theorem degree_gridY : gridY.totalDegree ≤ 5 :=
  degreeTerms x y degreeX degreeY _ (by decide)

/-- The summation polynomial `S = (v-2)² - 8s`. -/
theorem sourceFormula : source = (x*y-2)^2-8*(x+y) := by
  unfold source s v
  simp only [evalTerms]
  ring

theorem gridFormulaX : gridX = x*(x-1)*(x-2)*(x-3)*(x-5) := by
  unfold gridX
  simp only [evalTerms]
  linear_combination (x^4-2*x^3+4*x^2-x)*seventeen

theorem gridFormulaY : gridY = y*(y-1)*(y-2)*(y-3)*(y-5) := by
  unfold gridY
  simp only [evalTerms]
  linear_combination (y^4-2*y^3+4*y^2-y)*seventeen

open scoped BigOperators

/-- One point at infinity and eighteen affine points on the example curve. -/
theorem curvePointCount :
    1 + (Finset.univ.filter fun point : F × F =>
      point.2^2 = point.1^3 + 2*point.1 + 2).card = 19 := by
  decide

/-! ### The normal inverse on the grid -/

def labelSet : Finset F := {0,1,2,3,5}

def sourceValue (a b : F) : F := (a*b-2)^2-8*(a+b)

def gridDerivative (a : F) : F := ∏ b ∈ labelSet.erase a, (a-b)

theorem sourceNonzeroOnGrid :
    ∀ a b : F, a ∈ labelSet → b ∈ labelSet → sourceValue a b ≠ 0 := by
  decide

private theorem fermat17 : ∀ u : F, u ≠ 0 → u^16 = 1 := by
  decide

private theorem inverseAsPower (u : F) : u⁻¹ = u^15 := by
  by_cases hu : u = 0
  · simp [hu]
  have hp := fermat17 u hu
  symm
  apply eq_inv_of_mul_eq_one_left
  simpa only [pow_succ, mul_comm] using hp

/-- The Lagrange sum for `[x⁴y⁴]T` is 6. -/
theorem inverseTopCoefficientSum :
    (∑ a ∈ labelSet, ∑ b ∈ labelSet, (sourceValue a b * gridDerivative a * gridDerivative b)⁻¹)
      = (6 : F) := by
  simp only [inverseAsPower]
  decide

/-! ### Cap-seven derivation -/

def inputs : Set R := {source, gridX, gridY}

def legal (u row : R) : Prop := (u*row).totalDegree ≤ 7

/-- Membership in `V₇` for the system `{S, g(x), g(y)}`. -/
abbrev InV7 :=
  Derivable (F := F) {row | row ∈ inputs ∧ row.totalDegree ≤ 7} legal (LinearMap.mulLeft F)

private theorem sourceInV7 : InV7 source :=
  Derivable.seed ⟨by simp [inputs], degree_source.trans (by decide)⟩
private theorem gridXInV7 : InV7 gridX :=
  Derivable.seed ⟨by simp [inputs], degree_gridX.trans (by decide)⟩
private theorem gridYInV7 : InV7 gridY :=
  Derivable.seed ⟨by simp [inputs], degree_gridY.trans (by decide)⟩

private theorem mulInV7 {u row : R} {du dr : ℕ} (h : InV7 row)
    (hu : u.totalDegree ≤ du) (hr : row.totalDegree ≤ dr) (fits : du+dr≤7) :
    InV7 (u*row) :=
  Derivable.mul u ((MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hu hr).trans fits)) h

private theorem subInV7 {a b : R} (ha : InV7 a) (hb : InV7 b) : InV7 (a-b) := by
  have neg : InV7 (-b) := by
    simpa only [neg_one_smul] using Derivable.smul (-1:F) hb
  simpa only [sub_eq_add_neg] using Derivable.add ha neg

private theorem degreeNegX : (-x).totalDegree ≤ 1 := by
  simpa only [totalDegree_neg] using degreeX
private theorem degreeNegY : (-y).totalDegree ≤ 1 := by
  simpa only [totalDegree_neg] using degreeY

/-! #### Deriving `P` -/

private def correction_p : R :=
  evalTerms s v [(5, 1, 0), (-5, 0, 0)]

private theorem degree_correction_p : correction_p.totalDegree ≤ 1 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def pRow : R :=
  evalTerms s v [(1, 5, 0), (6, 4, 0), (-5, 3, 1), (7, 3, 0), (-7, 2, 1),
    (-4, 2, 0), (-1, 1, 1), (4, 1, 0), (3, 0, 0)]

private theorem degree_pRow : pRow.totalDegree ≤ 5 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private theorem identity_p : pRow + correction_p * source =
    gridX + gridY := by
  unfold pRow correction_p source gridX gridY
  simp only [evalTerms, s, v]
  linear_combination
    ((x+y)^2 * (x*y) - 3 * (x+y)^2 + 3 * (x+y) - (x*y)^2 + 2 * (x*y) - 1) * seventeen

private theorem pInV7 : InV7 pRow := by
  rw [eq_sub_of_add_eq identity_p]
  exact subInV7 (Derivable.add gridXInV7 gridYInV7) (mulInV7 sourceInV7 degree_correction_p degree_source (by decide))

/-! #### Deriving `Q` -/

private def correction_q : R :=
  evalTerms s v [(4, 2, 0), (1, 1, 0), (-2, 0, 1), (6, 0, 0)]

private theorem degree_correction_q : correction_q.totalDegree ≤ 2 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def qRow : R :=
  evalTerms s v [(-1, 4, 1), (-6, 3, 1), (-2, 3, 0), (-8, 2, 1), (-8, 2, 0),
    (-2, 1, 1), (-7, 1, 0), (6, 0, 1), (-7, 0, 0)]

private theorem degree_qRow : qRow.totalDegree ≤ 6 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private theorem identity_q : qRow + correction_q * source =
    (-y)*gridX + (-x)*gridY := by
  unfold qRow correction_q source gridX gridY
  simp only [evalTerms, s, v]
  linear_combination
    (-2 * (x+y)^3 - (x+y)^2 * (x*y) - (x+y) * (x*y)^2 + (x+y) * (x*y) - 3 * (x+y) + 1) * seventeen

private theorem qInV7 : InV7 qRow := by
  rw [eq_sub_of_add_eq identity_q]
  exact subInV7
    (.add (mulInV7 gridXInV7 degreeNegY degree_gridX (by decide))
      (mulInV7 gridYInV7 degreeNegX degree_gridY (by decide)))
    (mulInV7 sourceInV7 degree_correction_q degree_source (by decide))

/-! #### Deriving `R` -/

private def rP : R :=
  evalTerms s v [(4, 0, 1)]

private theorem degree_rP : rP.totalDegree ≤ 2 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def rQ : R :=
  evalTerms s v [(4, 1, 0)]

private theorem degree_rQ : rQ.totalDegree ≤ 1 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def correction_r : R :=
  evalTerms s v [(-3, 3, 0), (6, 2, 0), (-4, 1, 0)]

private theorem degree_correction_r : correction_r.totalDegree ≤ 3 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def rRow : R :=
  evalTerms s v [(2, 4, 0), (1, 3, 1), (-6, 3, 0), (1, 2, 0), (7, 1, 1),
    (5, 1, 0), (-5, 0, 1)]

private theorem degree_rRow : rRow.totalDegree ≤ 5 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private theorem identity_r : rRow + correction_r * source =
    rP * pRow + rQ * qRow := by
  unfold rRow correction_r source rP rQ pRow qRow
  simp only [evalTerms]
  linear_combination
    (2 * s^4 + s^3 * v^2 + s^3 * v - 2 * s^3
      + 2 * s^2 * v^2 + 5 * s^2 - s * v + s - v) * seventeen

private theorem rInV7 : InV7 rRow := by
  rw [eq_sub_of_add_eq identity_r]
  exact subInV7
    (.add (mulInV7 pInV7 degree_rP degree_pRow (by decide))
      (mulInV7 qInV7 degree_rQ degree_qRow (by decide)))
    (mulInV7 sourceInV7 degree_correction_r degree_source (by decide))

/-! #### Deriving `U` -/

private def uP : R :=
  evalTerms s v [(-7, 1, 0), (8, 0, 1), (-7, 0, 0)]

private theorem degree_uP : uP.totalDegree ≤ 2 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def uQ : R :=
  evalTerms s v [(3, 1, 0), (3, 0, 0)]

private theorem degree_uQ : uQ.totalDegree ≤ 1 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def uR : R :=
  evalTerms s v [(-5, 2, 0), (1, 1, 0), (-6, 0, 1)]

private theorem degree_uR : uR.totalDegree ≤ 2 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def correction_u : R :=
  evalTerms s v [(5, 3, 0), (-5, 2, 0), (1, 1, 0), (-4, 0, 0)]

private theorem degree_correction_u : correction_u.totalDegree ≤ 3 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def uRow : R :=
  evalTerms s v [(1, 3, 0), (5, 2, 0), (3, 1, 1), (-8, 1, 0), (-8, 0, 1),
    (8, 0, 0)]

private theorem degree_uRow : uRow.totalDegree ≤ 3 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private theorem identity_u : uRow + correction_u * source =
    uP * pRow + uQ * qRow + uR * rRow := by
  unfold uRow correction_u source uP uQ uR pRow qRow rRow
  simp only [evalTerms]
  linear_combination
    (s^6 + s^5 - 3 * s^4 * v + 4 * s^4 + 3 * s^3 * v^2
      - 7 * s^3 * v + 8 * s^3 + 3 * s^2 * v^2 + s^2
      + 3 * s * v^2 - s * v + 7 * s - 2 * v^2 - 2 * v
      + 2) * seventeen

private theorem uInV7 : InV7 uRow := by
  rw [eq_sub_of_add_eq identity_u]
  exact subInV7
    (.add (.add (mulInV7 pInV7 degree_uP degree_pRow (by decide))
        (mulInV7 qInV7 degree_uQ degree_qRow (by decide)))
      (mulInV7 rInV7 degree_uR degree_rRow (by decide)))
    (mulInV7 sourceInV7 degree_correction_u degree_source (by decide))

/-! #### Deriving `1` -/

private def oneP : R :=
  evalTerms s v [(-6, 1, 0), (-3, 0, 1), (-3, 0, 0)]

private theorem degree_oneP : oneP.totalDegree ≤ 2 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def oneQ : R :=
  evalTerms s v [(-2, 1, 0), (-1, 0, 0)]

private theorem degree_oneQ : oneQ.totalDegree ≤ 1 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def oneR : R :=
  evalTerms s v [(1, 2, 0), (-6, 1, 0), (-6, 0, 1)]

private theorem degree_oneR : oneR.totalDegree ≤ 2 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def oneU : R :=
  evalTerms s v [(4, 3, 0), (3, 2, 0), (-2, 1, 1), (-2, 1, 0), (-2, 0, 1)]

private theorem degree_oneU : oneU.totalDegree ≤ 3 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private def correction_final : R :=
  evalTerms s v [(-8, 3, 0), (-2, 2, 0), (5, 1, 0), (-5, 0, 0)]

private theorem degree_correction_final : correction_final.totalDegree ≤ 3 :=
  degreeTerms s v degreeSCoord degreeVCoord _ (by decide)

private theorem identity_final : (1 : R) + correction_final * source =
    oneP * pRow + oneQ * qRow + oneR * rRow + oneU * uRow := by
  unfold correction_final source oneP oneQ oneR oneU pRow qRow rRow uRow
  simp only [evalTerms]
  linear_combination
    (2 * s^5 - s^4 * v + 6 * s^4 - s^3 * v^2
      - 2 * s^3 * v - 2 * s^3 - s^2 * v^2
      + 2 * s^2 * v - 4 * s^2 + 2 * s * v^2 - s * v
      + 5 * s - 3 * v^2 + 3 * v - 1) * seventeen

/-- The displayed witness derives 1 at literal total degree at most seven. -/
theorem refutationAtSeven : InV7 (1 : R) := by
  rw [eq_sub_of_add_eq identity_final]
  exact subInV7
    (.add (.add (.add (mulInV7 pInV7 degree_oneP degree_pRow (by decide))
          (mulInV7 qInV7 degree_oneQ degree_qRow (by decide)))
        (mulInV7 rInV7 degree_oneR degree_rRow (by decide)))
      (mulInV7 uInV7 degree_oneU degree_uRow (by decide)))
    (mulInV7 sourceInV7 degree_correction_final degree_source (by decide))

end
end SemaevLastFallExample
