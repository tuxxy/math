module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Polarization on the diagonal exterior fibres

The cube relation gives the exact pair-difference decomposition in the
Picard group. A torsion translation changes a pullback by a torsion class,
so on closed fibres over a finite field one may remove the translations by
taking a common positive power before testing ampleness.
-/

@[expose] public section

namespace SemaevGeometry

open scoped BigOperators

variable {M P : Type*} [AddCommGroup M] [AddCommGroup P]

/-- The alternating relation for the Picard class of a pullback. -/
def PullbackCube (Q : M → P) : Prop :=
  ∀ x y z, Q (x+y+z) + Q x + Q y + Q z = Q (x+y) + Q (x+z) + Q (y+z)

private def cubeCross {Q : M → P} (cube : PullbackCube Q) (y : M) : M →+ P :=
  AddMonoidHom.mk' (fun x => Q (x+y) - Q x - Q y) fun x z => by
    have h := cube x z y
    have h' : Q (x+z+y) = Q (x+z) + Q (x+y) + Q (z+y) - Q x - Q z - Q y := by
      rw [← h]
      abel
    rw [h']
    abel

private theorem cube_zero {Q : M → P} (cube : PullbackCube Q) : Q 0 = 0 := by
  have h := cube 0 0 0
  simp only [add_zero] at h
  exact add_left_cancel (show Q 0 + Q 0 + Q 0 + Q 0 = Q 0 + Q 0 + Q 0 + 0 by
    simpa only [add_zero] using h)

/-- If the class of a constant pullback vanishes and the translating point
has order dividing `period`, the `period`-th powers of the two line bundles
have the same class. This needs the full cube relation but no symmetry. -/
theorem cube_translate_torsion {Q : M → P} (cube : PullbackCube Q) (f c : M)
    (constant : Q c = 0) (period : ℕ) (torsion : period • c = 0) :
    period • Q (f+c) = period • Q f := by
  have sum : Q (f+c) = Q f + (cubeCross cube f) c := by
    simp only [cubeCross, AddMonoidHom.mk'_apply, add_comm c f, constant, sub_zero]
    abel
  rw [sum, smul_add, ← map_nsmul, torsion, map_zero, add_zero]

private theorem cubeCross_eq_pairDifference {Q : M → P} (cube : PullbackCube Q)
    (symmetric : ∀ x, Q (-x) = Q x) (x y : M) :
    cubeCross cube y x = Q x + Q y - Q (x-y) := by
  have h := cube x y (-y)
  rw [add_neg_cancel_right, add_neg_cancel, symmetric, cube_zero cube, add_zero,
    ← sub_eq_add_neg] at h
  change Q (x+y) - Q x - Q y = _
  have combine : Q (x+y) = Q x + Q x + Q y + Q y - Q (x-y) := by rw [h, add_sub_cancel_right]
  rw [combine]
  abel

/-- The square power formula for a symmetric line bundle. -/
theorem cube_symmetric_nsmul {Q : M → P} (cube : PullbackCube Q)
    (symmetric : ∀ x, Q (-x) = Q x) (m : ℕ) (x : M) :
    Q (m • x) = m^2 • Q x := by
  induction m with
  | zero => simp [cube_zero cube]
  | succ m ih =>
    have diag : cubeCross cube x x = 2 • Q x := by
      simp [cubeCross_eq_pairDifference cube symmetric, cube_zero cube, two_nsmul]
    have cross := (cubeCross cube x).map_nsmul m x
    rw [diag] at cross
    have step : Q (m • x + x) = Q (m • x) + Q x + cubeCross cube x (m • x) := by
      change _ = _ + (Q (m • x + x) - Q (m • x) - Q x)
      abel
    rw [succ_nsmul, step, ih, cross, two_nsmul, smul_add]
    module

/-- The diagonal sum of the coordinate classes minus the pair-difference
classes gives the class pulled back along the sum morphism. -/
theorem cube_symmetric_sum_pairDifference {Q : M → P} (cube : PullbackCube Q)
    (symmetric : ∀ x, Q (-x) = Q x) {ι : Type*} [LinearOrder ι]
    (x : ι → M) (s : Finset ι) :
    Q (∑ i ∈ s, x i) + (∑ i ∈ s, ∑ j ∈ s, if i < j then Q (x i - x j) else 0) =
      s.card • (∑ i ∈ s, Q (x i)) := by
  refine Finset.induction_on_max s (by simp [cube_zero cube]) ?_
  intro a s max ih
  have new : a ∉ s := fun h => (lt_irrefl a) (max a h)
  have addCross : Q (∑ i ∈ insert a s, x i) =
      Q (∑ i ∈ s, x i) + Q (x a) + ∑ i ∈ s, cubeCross cube (x a) (x i) := by
    rw [Finset.sum_insert new, add_comm (x a), ← map_sum]
    change _ = _ + (Q ((∑ i ∈ s, x i) + x a) - Q (∑ i ∈ s, x i) - Q (x a))
    abel
  have row (i) (hi : i ∈ s) :
      (∑ j ∈ insert a s, if i < j then Q (x i - x j) else 0) =
        (∑ j ∈ s, if i < j then Q (x i - x j) else 0) + Q (x i - x a) := by
    rw [Finset.sum_insert new, ite_eq_left (max i hi), add_comm]
  have column : (∑ j ∈ insert a s, if a < j then Q (x a - x j) else 0) = 0 := by
    rw [Finset.sum_insert new, ite_eq_right (lt_irrefl _), zero_add]
    exact Finset.sum_eq_zero fun i hi => ite_eq_right (not_lt_of_gt (max i hi))
  rw [addCross, Finset.sum_insert new, column, zero_add, Finset.sum_congr rfl row,
    Finset.sum_add_distrib, Finset.sum_insert new, Finset.card_insert_of_notMem new]
  simp only [cubeCross_eq_pairDifference cube symmetric, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const]
  have sumIso := eq_sub_of_add_eq ih
  rw [sumIso, add_nsmul, one_nsmul, smul_add]
  abel

/-- The inverse bundle on the diagonal exterior cover has this exact
Picard class after the coordinate translation classes have been removed.
`A` is the magnitude of the negative angular twist and `B` the exterior
twist. The coefficient of the product polarization is `2*m*(m*A-k*B)`. -/
theorem signedFibre_inverse_polarization {Q : M → P} (cube : PullbackCube Q)
    (symmetric : ∀ x, Q (-x) = Q x) {k : ℕ} (x : Fin k → M) (m : ℕ) (A B : ℤ) :
    (2*A) • (∑ i, Q (m • x i)) - (2*(m : ℤ)*B) • Q (-(∑ i, x i)) =
      (2*(m : ℤ)*((m : ℤ)*A-(k : ℤ)*B)) • (∑ i, Q (x i)) +
        (2*(m : ℤ)*B) • (∑ i, ∑ j, if i < j then Q (x i - x j) else 0) := by
  have total := cube_symmetric_sum_pairDifference cube symmetric x Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at total
  rw [symmetric, eq_sub_of_add_eq total]
  simp only [cube_symmetric_nsmul cube symmetric, ← Finset.smul_sum]
  module

/-- Integer multiplication in the source multiplies the symmetric Picard class by the square. -/
theorem cube_symmetric_zsmul {Q : M → P} (cube : PullbackCube Q)
    (symmetric : ∀ x, Q (-x) = Q x) (a : ℤ) (x : M) :
    Q (a • x) = a^2 • Q x := by
  cases a with
  | ofNat a =>
    simpa only [Int.ofNat_eq_natCast, natCast_zsmul, ← Int.natCast_pow] using
      cube_symmetric_nsmul cube symmetric a x
  | negSucc a =>
    rw [show Int.negSucc a = -((a+1 : ℕ) : ℤ) by omega, neg_zsmul, symmetric, neg_sq,
      ← Int.natCast_pow, natCast_zsmul, natCast_zsmul]
    exact cube_symmetric_nsmul cube symmetric (a+1) x

private theorem cubeCross_comm {Q : M → P} (cube : PullbackCube Q) (x y : M) :
    cubeCross cube x y = cubeCross cube y x := by
  simp only [cubeCross, AddMonoidHom.mk'_apply]
  rw [add_comm x y]
  abel

private theorem cubeCross_zsmul {Q : M → P} (cube : PullbackCube Q)
    (a b : ℤ) (x y : M) :
    cubeCross cube (a • x) (b • y) = (a*b) • cubeCross cube x y := by
  rw [map_zsmul, cubeCross_comm cube (a • x) y, map_zsmul, cubeCross_comm cube y x,
    smul_smul, mul_comm b a]

/-- Expand a weighted sum under the cube relation, preserving the exact Picard class.
The cross terms are counted once, so the identity requires no cancellation of a factor of two. -/
theorem cube_weighted_sum {Q : M → P} (cube : PullbackCube Q)
    (symmetric : ∀ x, Q (-x) = Q x) {ι : Type*} [LinearOrder ι]
    (x : ι → M) (a : ι → ℤ) (s : Finset ι) :
    Q (∑ i ∈ s, a i • x i) =
      (∑ i ∈ s, (a i)^2 • Q (x i)) +
        ∑ i ∈ s, ∑ j ∈ s, if i < j then
          (a i * a j) • (Q (x i + x j) - Q (x i) - Q (x j)) else 0 := by
  change Q (∑ i ∈ s, a i • x i) = (∑ i ∈ s, (a i)^2 • Q (x i)) +
    ∑ i ∈ s, ∑ j ∈ s, if i < j then (a i * a j) • cubeCross cube (x j) (x i) else 0
  refine Finset.induction_on_max s (by simp [cube_zero cube]) ?_
  intro b s max ih
  have new : b ∉ s := fun h => (lt_irrefl b) (max b h)
  have expand : Q (∑ i ∈ insert b s, a i • x i) =
      Q (∑ i ∈ s, a i • x i) + (a b)^2 • Q (x b) +
        ∑ i ∈ s, (a i * a b) • cubeCross cube (x b) (x i) := by
    rw [Finset.sum_insert new, ← cube_symmetric_zsmul cube symmetric, add_comm (a b • x b)]
    have cross : (∑ i ∈ s, (a i * a b) • cubeCross cube (x b) (x i)) =
        cubeCross cube (a b • x b) (∑ i ∈ s, a i • x i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [cubeCross_zsmul, mul_comm (a b)]
    rw [cross]
    change _ = _ + (Q ((∑ i ∈ s, a i • x i) + a b • x b) -
      Q (∑ i ∈ s, a i • x i) - Q (a b • x b))
    abel
  have row (i) (hi : i ∈ s) :
      (∑ j ∈ insert b s, if i < j then (a i * a j) • cubeCross cube (x j) (x i) else 0) =
        (∑ j ∈ s, if i < j then (a i * a j) • cubeCross cube (x j) (x i) else 0) +
          (a i * a b) • cubeCross cube (x b) (x i) := by
    rw [Finset.sum_insert new, ite_eq_left (max i hi), add_comm]
  have column : (∑ j ∈ insert b s, if b < j then (a b * a j) • cubeCross cube (x j) (x b) else 0) = 0 := by
    rw [Finset.sum_insert new, ite_eq_right (lt_irrefl _), zero_add]
    exact Finset.sum_eq_zero fun i hi => ite_eq_right (not_lt_of_gt (max i hi))
  rw [expand, ih, Finset.sum_insert new, Finset.sum_insert new, column, zero_add,
    Finset.sum_congr rfl row, Finset.sum_add_distrib]
  abel

/-- A constant shift contributes only a sum of single-coordinate terms.
If the shift is a constant morphism to the elliptic curve, its own pullback class is zero. -/
theorem cube_weighted_translate {Q : M → P} (cube : PullbackCube Q)
    {ι : Type*} (x : ι → M) (a : ι → ℤ) (s : Finset ι) (c : M) (hc : Q c = 0) :
    Q ((∑ i ∈ s, a i • x i) + c) =
      Q (∑ i ∈ s, a i • x i) +
        ∑ i ∈ s, a i • (Q (x i + c) - Q (x i)) := by
  have sum : (∑ i ∈ s, a i • (Q (x i + c) - Q (x i))) =
      cubeCross cube c (∑ i ∈ s, a i • x i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    simp only [cubeCross, AddMonoidHom.mk'_apply, hc, sub_zero]
  rw [sum]
  change _ = _ + (Q ((∑ i ∈ s, a i • x i) + c) - Q (∑ i ∈ s, a i • x i) - Q c)
  rw [hc]
  abel

end SemaevGeometry
