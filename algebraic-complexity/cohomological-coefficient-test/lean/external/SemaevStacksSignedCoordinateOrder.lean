module

public import Mathlib.Logic.Equiv.Fin.Basic

/-! Coordinate order for the mixed coefficient and signed-fibre calculations. -/

@[expose] public section

namespace SemaevGeometry.StacksFibreVanishing

/-- The eliminated exterior coordinate is the head. The remaining coordinates
are ordered with all angular slots before the other exterior slots. -/
def signedCoordinateIndex (k m : ℕ) : Option (Fin k ⊕ Fin m) ≃ Fin (k+m+1) :=
  (Equiv.optionCongr finSumFinEquiv).trans (finSuccEquiv (k+m)).symm

theorem signedCoordinateIndex_apply {k m : ℕ} (t : Option (Fin k ⊕ Fin m)) :
    signedCoordinateIndex k m t =
      t.elim 0 (fun i => ((finSumFinEquiv : Fin k ⊕ Fin m ≃ Fin (k+m)) i).succ) := by
  cases t <;> simp [signedCoordinateIndex]

/-- The angular factors carry the negative twist, with the other factors exterior. -/
def signedProjectiveDegree (k m : ℕ) (A B : ℤ) (i : Fin (k+m+1)) : ℤ :=
  ((signedCoordinateIndex k m).symm i).elim B
    (Sum.elim (fun _ => -A) (fun _ => B))

/-- Angular slots retain their index. The first exterior slot becomes `none`. -/
def mixedCoordinateSlots {k m : ℕ} :
    Fin k ⊕ Fin (m+1) ≃ Option (Fin k ⊕ Fin m) where
  toFun := Sum.elim (fun i => some (.inl i))
    (fun j => ((finSuccEquiv m) j).map Sum.inr)
  invFun := fun
    | none => .inr 0
    | some (.inl i) => .inl i
    | some (.inr j) => .inr j.succ
  left_inv := by
    intro i
    rcases i with i | i
    · rfl
    · exact Fin.cases (by simp) (fun j => by simp) i
  right_inv := by
    rintro (_ | (i | j))
    · simp
    · rfl
    · simp

/-- Identify the two families of retained axes with the order used in the
signed-fibre vanishing theorem. The first exterior axis is the eliminated one. -/
def mixedSignedOrder {U V : Type*} {k m : ℕ}
    (angular : U ≃ Fin k) (exterior : V ≃ Fin (m+1)) :
    U ⊕ V ≃ Fin (k+m+1) :=
  (Equiv.sumCongr angular exterior).trans
    (mixedCoordinateSlots.trans (signedCoordinateIndex k m))

/-- In the signed-fibre coordinate order, the output twists of the coefficient
test assign exactly the same degree on every axis. -/
theorem signedProjectiveDegree_eq_mixed {U V : Type*} {k m : ℕ}
    (angular : U ≃ Fin k) (exterior : V ≃ Fin (m+1)) (A B : ℤ)
    (i : Fin (k+m+1)) :
    signedProjectiveDegree k m A B i =
      ((mixedSignedOrder angular exterior).symm i).elim (fun _ => -A) (fun _ => B) := by
  obtain ⟨j, rfl⟩ := (mixedSignedOrder angular exterior).surjective i
  rw [Equiv.symm_apply_apply, signedProjectiveDegree]
  change (((signedCoordinateIndex k m).symm
    ((signedCoordinateIndex k m) (mixedCoordinateSlots ((Equiv.sumCongr angular exterior) j))))).elim B
      (Sum.elim (fun _ => -A) (fun _ => B)) = _
  rw [Equiv.symm_apply_apply]
  rcases j with j | j
  · rfl
  · change (((finSuccEquiv m) (exterior j)).map Sum.inr).elim B
      (Sum.elim (fun _ => -A) (fun _ => B)) = B
    cases (finSuccEquiv m) (exterior j) <;> rfl

end SemaevGeometry.StacksFibreVanishing

#print axioms SemaevGeometry.StacksFibreVanishing.signedProjectiveDegree_eq_mixed
