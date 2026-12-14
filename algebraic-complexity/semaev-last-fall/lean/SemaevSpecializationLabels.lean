module

public import SemaevGenericSpecialization

/-!
# Distinct labels in the fixed-sum specialization

After the last point of each block is expanded, a relation within the
parameter bounds must be constant on every block and zero on reserves.
Such a nonzero relation uses at least one full block.
-/

@[expose] public section

namespace SemaevLastFall

section ShortRelations

variable {B R G : Type*} [Fintype B] [Fintype R] [AddCommGroup G]

/-- A combination of fewer signed occurrences than the block length
cannot give a nonzero relation among the specialized labels. -/
theorem noRelationBelowBlockSize {r : ℕ} (T : G) (free : B → Fin r → G)
    (reserve : R → G) (independent : FixedSumParametersIndependent (2*(r+1)) T free reserve)
    (c : BlockLabel B R (r+1) → ℤ) (budget : (∑ l, (c l).natAbs) < r+1)
    (relation : (∑ l, c l • pointOfLabel T free reserve l) = 0) : c = 0 := by
  classical
  let cLast (b : B) := c (.inl (b, Fin.last r))
  let inside (b : B) := ∑ i : Fin (r+1), (c (.inl (b,i))).natAbs
  have insideBudget : (∑ b, inside b) < r+1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at budget
    exact (Nat.le_add_right _ _).trans_lt budget
  have labelBound (l : BlockLabel B R (r+1)) : (c l).natAbs < r+1 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans_lt budget
  have lastBound (b : B) : (cLast b).natAbs ≤ inside b :=
    Finset.single_le_sum (f := fun i : Fin (r+1) => (c (.inl (b,i))).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last r))
  have targetBound : (∑ b, cLast b).natAbs ≤ 2*(r+1) := by
    have sumUpper := (Int.natAbs_sum_le Finset.univ cLast).trans
      (Finset.sum_le_sum fun b _ => lastBound b)
    exact (sumUpper.trans_lt insideBudget).le.trans (by omega)
  have freeBound (b : B) (i : Fin r) :
      (c (.inl (b,i.castSucc)) - cLast b).natAbs ≤ 2*(r+1) := by
    have sumUpper := Int.natAbs_sub_le (c (.inl (b,i.castSucc))) (cLast b)
    have first := labelBound (.inl (b,i.castSucc))
    have second := labelBound (.inl (b,Fin.last r))
    change (cLast b).natAbs < r+1 at second
    omega
  rw [expandBlockSum] at relation
  obtain ⟨_, freeZero, reserveZero⟩ :=
    independent _ _ _ targetBound freeBound
      (fun j => (labelBound (.inr j)).le.trans (by omega)) relation
  have equalInBlock (b : B) (j : Fin (r+1)) : c (.inl (b,j)) = cLast b :=
    Fin.lastCases rfl (fun i => sub_eq_zero.mp (freeZero b i)) j
  have lastZero (b : B) : cLast b = 0 := by
    by_contra! nonzero
    have pos : 1 ≤ (cLast b).natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_eq_zero.not.mpr nonzero)
    have atLeast : r+1 ≤ inside b := by
      calc
        r+1 = ∑ _j : Fin (r+1), 1 := by simp
        _ ≤ inside b := by
          apply Finset.sum_le_sum
          intro j _
          rw [equalInBlock b j]
          exact pos
    have atMost : inside b < r+1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)).trans_lt insideBudget
    exact (not_lt_of_ge atLeast) atMost
  funext l
  cases l with
  | inl pair => exact (equalInBlock pair.1 pair.2).trans (lastZero pair.1)
  | inr j => exact reserveZero j

open scoped Classical in
private theorem twoLabelRelationCountsZero {r : ℕ} (rTwo : 2 ≤ r)
    (T : G) (free : B → Fin r → G) (reserve : R → G)
    (independent : FixedSumParametersIndependent (2*(r+1)) T free reserve)
    (l k : BlockLabel B R (r+1)) (ε : ℤ) (unit : ε.natAbs = 1)
    (relation : pointOfLabel T free reserve l + ε • pointOfLabel T free reserve k = 0) :
    (fun j : BlockLabel B R (r+1) => (if j=l then (1:ℤ) else 0) + (if j=k then ε else 0)) = 0 := by
  classical
  let c (j : BlockLabel B R (r+1)) := (if j=l then (1:ℤ) else 0) + (if j=k then ε else 0)
  change c = 0
  have budget : (∑ j, (c j).natAbs) ≤ 2 := by
    calc
      (∑ j, (c j).natAbs) ≤ ∑ j : BlockLabel B R (r+1),
          ((if j=l then (1:ℤ) else 0).natAbs + (if j=k then ε else 0).natAbs) :=
        Finset.sum_le_sum fun _ _ => Int.natAbs_add_le _ _
      _ = 2 := by
        rw [Finset.sum_add_distrib]
        simp [apply_ite Int.natAbs, unit]
  have total : (∑ j, c j • pointOfLabel T free reserve j) =
      pointOfLabel T free reserve l + ε • pointOfLabel T free reserve k := by
    simp only [c, add_zsmul, ite_smul, zero_zsmul, one_zsmul, Finset.sum_add_distrib]
    simp
  exact noRelationBelowBlockSize T free reserve independent c
    (budget.trans_lt (by omega)) (total.trans relation)

/-- The specialization gives distinct label points even after identifying
opposite points. This needs at least three labels per block. -/
theorem pointOfLabel_eq_or_eq_neg_imp_eq {r : ℕ} (rTwo : 2 ≤ r)
    (T : G) (free : B → Fin r → G) (reserve : R → G)
    (independent : FixedSumParametersIndependent (2*(r+1)) T free reserve)
    {l k : BlockLabel B R (r+1)}
    (equal : pointOfLabel T free reserve l = pointOfLabel T free reserve k ∨
      pointOfLabel T free reserve l = -pointOfLabel T free reserve k) : l=k := by
  classical
  by_contra different
  rcases equal with same | opposite
  · have rel : pointOfLabel T free reserve l + (-1:ℤ) • pointOfLabel T free reserve k = 0 := by
      simp [same]
    have counts := twoLabelRelationCountsZero rTwo T free reserve independent l k (-1)
      (by decide) rel
    have impossible := congrFun counts l
    simp [different] at impossible
  · have rel : pointOfLabel T free reserve l + (1:ℤ) • pointOfLabel T free reserve k = 0 := by
      simp [opposite]
    have counts := twoLabelRelationCountsZero rTwo T free reserve independent l k 1
      (by decide) rel
    have impossible := congrFun counts l
    simp [different] at impossible

/-- Every specialized label is an affine point once the block length
exceeds one. -/
theorem pointOfLabel_ne_zero_of_independent {r : ℕ} (rPos : 0 < r)
    (T : G) (free : B → Fin r → G) (reserve : R → G)
    (independent : FixedSumParametersIndependent (2*(r+1)) T free reserve)
    (l : BlockLabel B R (r+1)) : pointOfLabel T free reserve l ≠ 0 := by
  classical
  intro zero
  let c (j : BlockLabel B R (r+1)) : ℤ := if j=l then 1 else 0
  have budget : (∑ j, (c j).natAbs) = 1 := by simp [c,apply_ite Int.natAbs]
  have rel : (∑ j, c j • pointOfLabel T free reserve j) = 0 := by
    simp [c,ite_smul,zero]
  have counts := noRelationBelowBlockSize T free reserve independent c (by rw [budget]; omega) rel
  have impossible := congrFun counts l
  simp [c] at impossible

theorem specializationTarget_ne_zero {r : ℕ}
    (T : G) (free : B → Fin r → G) (reserve : R → G)
    (independent : FixedSumParametersIndependent (2*(r+1)) T free reserve) :
    T ≠ 0 := by
  intro h
  have rel : (1:ℤ) • T + (∑ b, ∑ i : Fin r, (0:ℤ) • free b i) +
      (∑ j, (0:ℤ) • reserve j) = 0 := by simp [h]
  have impossible := (independent 1 (fun _ _ => 0) (fun _ => 0) (by simp; omega)
    (by simp) (by simp) rel).1
  exact Int.one_ne_zero impossible

end ShortRelations

section AffineAbscissas

variable {K B R : Type*} [Field K] [DecidableEq K] [Fintype B] [Fintype R]
  {W : WeierstrassCurve.Affine K}

/-- The abscissas of the label points are pairwise distinct. -/
theorem specializationPointAbscissas_injective {r : ℕ} (rTwo : 2 ≤ r)
    (T : W.Point) (free : B → Fin r → W.Point) (reserve : R → W.Point)
    (independent : FixedSumParametersIndependent (2*(r+1)) T free reserve) :
    Function.Injective (fun l => pointAbscissa (pointOfLabel T free reserve l)) := by
  intro l k eq
  exact pointOfLabel_eq_or_eq_neg_imp_eq rTwo T free reserve independent
    ((pointAbscissaEqIff _ _).mp eq)

/-- Coordinate labels representing the specialized points inherit their
distinctness. -/
theorem specializationLabels_injective {r : ℕ} (rTwo : 2 ≤ r)
    (T : W.Point) (free : B → Fin r → W.Point) (reserve : R → W.Point)
    (independent : FixedSumParametersIndependent (2*(r+1)) T free reserve)
    (x : BlockLabel B R (r+1) → K)
    (lift : ∀ l, pointAbscissa (pointOfLabel T free reserve l) = some (x l)) :
    Function.Injective x := by
  intro l k eq
  apply specializationPointAbscissas_injective rTwo T free reserve independent
  simp only [lift, eq]

/-- The specialization provides distinct finite labels and their lifts
from the same independence hypothesis. -/
theorem specializationLabelAbscissas {r : ℕ} (rTwo : 2 ≤ r)
    (T : W.Point) (free : B → Fin r → W.Point) (reserve : R → W.Point)
    (independent : FixedSumParametersIndependent (2*(r+1)) T free reserve) :
    ∃ x : BlockLabel B R (r+1) → K, Function.Injective x ∧
      ∀ l, pointAbscissa (pointOfLabel T free reserve l) = some (x l) := by
  let x (l : BlockLabel B R (r+1)) := (pointOfLabel T free reserve l).xRep 0
  have lift (l : BlockLabel B R (r+1)) : pointAbscissa (pointOfLabel T free reserve l) = some (x l) := by
    have nonzero := pointOfLabel_ne_zero_of_independent (by omega : 0<r) T free reserve independent l
    change pointAbscissa (pointOfLabel T free reserve l) =
      some ((pointOfLabel T free reserve l).xRep 0)
    cases h : pointOfLabel T free reserve l with
    | zero =>
      exact (nonzero (h.trans WeierstrassCurve.Affine.Point.zero_def.symm)).elim
    | some a y ha =>
      simp [pointAbscissa]
  exact ⟨x,specializationLabels_injective rTwo T free reserve independent x lift,lift⟩

/-- The same fixed-sum independence guarantees a finite target abscissa. -/
theorem specializationTargetAbscissa {r : ℕ}
    (T : W.Point) (free : B → Fin r → W.Point) (reserve : R → W.Point)
    (independent : FixedSumParametersIndependent (2*(r+1)) T free reserve) :
    ∃ t : K, pointAbscissa T = some t := by
  have nonzero := specializationTarget_ne_zero T free reserve independent
  cases T with
  | zero => exact (nonzero rfl).elim
  | some x y h => exact ⟨x,rfl⟩

end AffineAbscissas

end SemaevLastFall
