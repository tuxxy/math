module

public import SemaevStacksSignedZeroSupport
public import SemaevRectangularSlice

/-! The signed-fibre equation of a retained leading face, in any axis order. -/

public noncomputable section

namespace SemaevGeometry.SchemeFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MvPolynomial SemaevLastFall
open scoped BigOperators CategoryTheory.MonObj MonoidalCategory

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- A permutation of the inputs relabels the sign choices of the signed sum. -/
private theorem exists_signedSum_permuted {G : Type u} [AddCommGroup G] {j : ℕ}
    (e : Equiv.Perm (Fin j)) (P : Fin j → G) (Q : G) :
    (∃ signs : Fin j → Bool, (∑ i, if signs i then -P (e i) else P (e i)) = Q) ↔
    ∃ signs : Fin j → Bool, (∑ i, if signs i then -P i else P i) = Q := by
  constructor
  · rintro ⟨signs, total⟩
    refine ⟨signs ∘ e.symm, ?_⟩
    rw [← Equiv.sum_comp e (fun i => if (signs ∘ e.symm) i then -P i else P i)]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using total
  · rintro ⟨signs, total⟩
    refine ⟨signs ∘ e, ?_⟩
    exact (Equiv.sum_comp e (fun i => if signs i then -P i else P i)).trans total

set_option backward.isDefEq.respectTransparency false in
/-- The zero predicate of a powered summation face is invariant under permuting
the projective coordinates of the lifted elliptic points. -/
theorem homogeneousEval_rename_recursiveSemaevAt_pow_zero_iff
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n exponent : ℕ}
    (positive : 0 < exponent) (e : Equiv.Perm (Fin (n+1)))
    (P : Fin (n+1) → W.Point) (Q : W.Point) (t : K) (target : pointAbscissa Q = some t) :
    let z := fun i => semaevProjectivePair (pointAbscissa (P i))
    homogeneousEval (exponent * 2^n) z
      (rename e ((recursiveSemaevAt n W t)^exponent)) = 0 ↔
    homogeneousEval (exponent * 2^n) z ((recursiveSemaevAt n W t)^exponent) = 0 := by
  let z := fun i => semaevProjectivePair (pointAbscissa (P i))
  change homogeneousEval _ z (rename e _) = 0 ↔ _
  rw [homogeneousEval_rename]
  have h (R : Fin (n+1) → W.Point) :
      homogeneousEval (exponent * 2^n) (fun i => semaevProjectivePair (pointAbscissa (R i)))
        ((recursiveSemaevAt n W t)^exponent) = 0 ↔
      ∃ signs : Fin (n+1) → Bool, (∑ i, if signs i then -R i else R i) = Q := by
    rw [← eval_multihomogenize]
    exact (eval_multihomogenize_recursiveSemaevAt_pow_zero_iff n exponent W t
      (fun i => pointAbscissa (R i)) positive).trans
      (by rw [eval_multihomogenize_semaevProjectivePairs]
          simpa only [target] using recursiveSemaevZeroIffSignedFixedTarget n R Q)
  exact (h (P ∘ e)).trans ((exists_signedSum_permuted e P Q).trans (h P).symm)


/-- Reading a leading face in a different retained-axis order does not change
the signed zero test. This lets the geometry use the order of the coefficient factors. -/
theorem homogeneousEval_frozenLeadingFace_zero_iff
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n : ℕ} (t : K)
    (frozen : Finset (Fin (n+1))) (fits : frozen.card ≤ n)
    (axes : Fin (n-frozen.card+1) ≃ SliceExterior frozen)
    (P : Fin (n-frozen.card+1) → W.Point) (Q : W.Point) (target : pointAbscissa Q = some t) :
    let z := fun i => semaevProjectivePair (pointAbscissa (P i))
    homogeneousEval (2^n) z
      (rename axes.symm (frozenLeadingFace (recursiveSemaevAt n W t) frozen (2^n))) = 0 ↔
    homogeneousEval (2^n) z
      ((recursiveSemaevAt (n-frozen.card) W t)^(2^frozen.card)) = 0 := by
  obtain ⟨naturalOrder, face⟩ := frozenLeadingFace_recursiveSemaev n 1 W t frozen fits
  simp only [pow_one, one_mul, mul_one] at face
  dsimp only
  rw [face, rename_rename]
  have degree : 2^frozen.card * 2^(n-frozen.card) = (2 : ℕ)^n := by
    rw [← pow_add, Nat.add_sub_of_le fits]
  rw [← degree]
  exact homogeneousEval_rename_recursiveSemaevAt_pow_zero_iff (by positivity)
    (naturalOrder.trans axes.symm) P Q t target

omit [IsAlgClosed K] [DecidableEq K] in
/-- The coefficient on the full-degree monomial survives passing to the chosen
order of the retained axes. In particular the resulting section is nonzero. -/
theorem rename_frozenLeadingFace_recursiveSemaev_ne_zero {W : WeierstrassCurve K} {n l : ℕ}
    (t : K) (frozen : Finset (Fin (n+1))) (axes : Fin l ≃ SliceExterior frozen) :
    rename axes.symm (frozenLeadingFace (recursiveSemaevAt n W t) frozen (2^n)) ≠ 0 := by
  intro zero
  have faceZero : frozenLeadingFace (recursiveSemaevAt n W t) frozen (2^n) = 0 :=
    (rename_injective axes.symm axes.symm.injective) (zero.trans (map_zero _).symm)
  have coeff := frozenLeadingFace_recursiveSemaev_topCoefficient n W t frozen
  simp [faceZero] at coeff

end SemaevGeometry.SchemeFibre

#print axioms SemaevGeometry.SchemeFibre.homogeneousEval_rename_recursiveSemaevAt_pow_zero_iff
#print axioms SemaevGeometry.SchemeFibre.homogeneousEval_frozenLeadingFace_zero_iff
#print axioms SemaevGeometry.SchemeFibre.rename_frozenLeadingFace_recursiveSemaev_ne_zero
