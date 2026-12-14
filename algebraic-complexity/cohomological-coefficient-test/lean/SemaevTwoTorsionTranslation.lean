module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

public section

namespace SemaevGeometry.Abscissa

universe u

variable {K : Type u} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- The derivative factor at a finite two-torsion point is nonzero. -/
theorem twoTorsion_beta_ne_zero (W : WeierstrassCurve.Affine K)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    {α : K} (h : W.Nonsingular α 0) : 3*α^2 + W.a₄ ≠ 0 := by
  have h' := ((W.nonsingular_iff α 0).mp h).2
  simpa [short₁, short₂, short₃, ne_comm] using h'

/-- On the open `x ≠ α`, the actual affine addition formulas for `(α,0)`
are the reciprocal formulas in the shifted abscissa `u = x-α`. -/
theorem addTwoTorsion_coordinates (W : WeierstrassCurve.Affine K)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    {α x y : K} (ht : W.Equation α 0) (hp : W.Equation x y) (hne : x ≠ α) :
    let u := x - α
    let β := 3*α^2+W.a₄
    let ℓ := W.slope x α y 0
    W.addX x α ℓ = α + β/u ∧ W.addY x α y ℓ = -(β*y)/u^2 := by
  dsimp only
  rw [W.slope_of_X_ne hne, sub_zero]
  have hroot : α^3 + W.a₄*α + W.a₆ = 0 := by
    simpa [short₁, short₂, short₃] using ((W.equation_iff α 0).mp ht).symm
  have heq : y^2 = x^3 + W.a₄*x + W.a₆ := by
    simpa [short₁, short₂, short₃] using (W.equation_iff x y).mp hp
  have hshift : y^2 = (x-α)^3 + 3*α*(x-α)^2 + (3*α^2+W.a₄)*(x-α) := by
    linear_combination heq + hroot
  have hu : x-α ≠ 0 := sub_ne_zero.mpr hne
  have hX : W.addX x α (y/(x-α)) = α + (3*α^2+W.a₄)/(x-α) := by
    simp only [WeierstrassCurve.Affine.addX, short₁, short₂, zero_mul, add_zero, sub_zero]
    field_simp [hu]
    rw [hshift]
    ring
  refine ⟨hX, ?_⟩
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, short₁, short₃, zero_mul, sub_zero, hX]
  field_simp [hu]
  ring

/-- Four distinct translations suffice to move any pair into the affine
addition chart. The forbidden points for the second translate are zero and
the first translate with either sign. -/
theorem exists_affine_addition_shifts {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (large : 3 < T.card) (P Q : G) :
    ∃ t ∈ T, ∃ s ∈ T, P+t ≠ 0 ∧ Q+s ≠ 0 ∧ Q+s ≠ P+t ∧ Q+s ≠ -(P+t) := by
  have nontrivial : ({-P} : Finset G).card < T.card := by simpa using (by omega : 1 < T.card)
  obtain ⟨t, ht, hnt⟩ := Finset.exists_mem_notMem_of_card_lt_card nontrivial
  let forbidden : Finset G := {-Q, P+t-Q, -(P+t)-Q}
  have bound : forbidden.card ≤ 3 := Finset.card_le_three
  obtain ⟨s, hs, hns⟩ := Finset.exists_mem_notMem_of_card_lt_card (bound.trans_lt large)
  have avoid : s ≠ -Q ∧ s ≠ P+t-Q ∧ s ≠ -(P+t)-Q := by
    simpa [forbidden] using hns
  have undo (x shift : G) : shift = (x+shift)-x := by abel
  refine ⟨t, ht, s, hs, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hnt (Finset.mem_singleton.mpr ((undo P t).trans (by simp [h])))
  · intro h
    exact avoid.1 ((undo Q s).trans (by simp [h]))
  · intro h
    exact avoid.2.1 ((undo Q s).trans (by rw [h]))
  · intro h
    exact avoid.2.2 ((undo Q s).trans (by rw [h]))

section ChartEquations

variable {R : Type u} [CommRing R]

/-- Clearing the denominators in the translation by `(α,0)` gives one identity
that applies uniformly on the finite chart and the reciprocal chart. -/
theorem twoTorsion_translation_cubic (a b α X Z : R) (root : α^3+a*α+b = 0) :
    let β := 3*α^2+a
    let d := X-α*Z
    let H := α*d+β*Z
    d*(H^3+a*H*d^2+b*d^3) = β^2*Z*(X^3+a*X*Z^2+b*Z^3) := by
  dsimp only
  linear_combination ((X-α*Z)^4-(3*α^2+a)^2*Z^4)*root

/-- The translated coordinates satisfy the finite chart equation wherever
`d` is invertible. -/
theorem twoTorsion_finite_chart (a b β H y : R) (d : Rˣ)
    (relation : β^2*y^2 = (d : R)*(H^3+a*H*(d : R)^2+b*(d : R)^3)) :
    let X := H*(↑d⁻¹ : R)
    let Y := -β*y*(↑d⁻¹ : R)^2
    Y^2 = X^3+a*X+b := by
  dsimp only
  let r : R := ↑d⁻¹
  have h : (d : R)*r = 1 := Units.mul_inv d
  change (-β*y*r^2)^2 = (H*r)^3+a*(H*r)+b
  calc
    _ = (β^2*y^2)*r^4 := by ring
    _ = (H*r)^3*((d : R)*r) + a*(H*r)*((d : R)*r)^3 + b*((d : R)*r)^4 := by
      rw [relation]
      ring
    _ = _ := by simp [h]

/-- The translated coordinates satisfy the reciprocal chart equation wherever
`H` is invertible. -/
theorem twoTorsion_reciprocal_chart (a b β d y : R) (H : Rˣ)
    (relation : β^2*y^2 = d*((H : R)^3+a*(H : R)*d^2+b*d^3)) :
    let s := d*(↑H⁻¹ : R)
    let v := -β*y*(↑H⁻¹ : R)^2
    v^2 = s+a*s^3+b*s^4 := by
  dsimp only
  let r : R := ↑H⁻¹
  have h : (H : R)*r = 1 := Units.mul_inv H
  change (-β*y*r^2)^2 = d*r+a*(d*r)^3+b*(d*r)^4
  calc
    _ = (β^2*y^2)*r^4 := by ring
    _ = (d*r)*((H : R)*r)^3 + a*((H : R)*r)*(d*r)^3 + b*(d*r)^4 := by
      rw [relation]
      ring
    _ = _ := by simp [h]

end ChartEquations

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.twoTorsion_beta_ne_zero
#print axioms SemaevGeometry.Abscissa.addTwoTorsion_coordinates
#print axioms SemaevGeometry.Abscissa.exists_affine_addition_shifts

#print axioms SemaevGeometry.Abscissa.twoTorsion_translation_cubic
#print axioms SemaevGeometry.Abscissa.twoTorsion_finite_chart
#print axioms SemaevGeometry.Abscissa.twoTorsion_reciprocal_chart
