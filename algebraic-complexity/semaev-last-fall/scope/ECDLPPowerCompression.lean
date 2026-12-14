import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! A common short multiplier makes several exponent residues small. -/

open scoped BigOperators

namespace ECDLPPowerCompression

theorem close_exponent_residues {k modulus steps : ℕ}
    (boxes width exponent : Fin k → ℕ) (hmodulus : 0 < modulus)
    (hwidth : ∀ i, 0 < width i) (hcover : ∀ i, modulus ≤ boxes i * width i)
    (hcount : (∏ i, boxes i) < steps + 1) :
    ∃ t : ℕ, 0 < t ∧ t ≤ steps ∧ ∃ small : Fin k → ℤ,
      (∀ i, (small i).natAbs < width i) ∧
      ∀ i, (small i : ℤ) ≡ ((t * exponent i : ℕ) : ℤ) [ZMOD (modulus : ℤ)] := by
  let residue (j : Fin (steps + 1)) (i : Fin k) := (j.val * exponent i) % modulus
  let bucket (j : Fin (steps + 1)) (i : Fin k) : Fin (boxes i) :=
    ⟨residue j i / width i, by
      apply (Nat.div_lt_iff_lt_mul (hwidth i)).2
      exact (Nat.mod_lt _ hmodulus).trans_le (hcover i)⟩
  have hnot : ¬ Function.Injective bucket := by
    intro hinj
    have hcard := Fintype.card_le_of_injective bucket hinj
    simp only [Fintype.card_fin, Fintype.card_pi] at hcard
    omega
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnot
  have hpair : ∃ a b : Fin (steps + 1), a < b ∧ bucket a = bucket b := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hlt, heq.symm⟩
  obtain ⟨a, b, hab, hs⟩ := hpair
  let t := b.val - a.val
  let small (i : Fin k) : ℤ := (residue b i : ℤ) - (residue a i : ℤ)
  have hlt : a.val < b.val := hab
  have hstep := b.isLt
  refine ⟨t, by dsimp [t]; omega, by dsimp [t]; omega, small, ?_, ?_⟩
  · intro l
    have hdiv : residue a l / width l = residue b l / width l :=
      congrArg Fin.val (congrFun hs l)
    have hremA := Nat.mod_add_div (residue a l) (width l)
    have hremB := Nat.mod_add_div (residue b l) (width l)
    rw [← hdiv] at hremB
    have hA := Nat.mod_lt (residue a l) (hwidth l)
    have hB := Nat.mod_lt (residue b l) (hwidth l)
    change (↑(residue b l) - ↑(residue a l) : ℤ).natAbs < width l
    omega
  · intro l
    have hA : ((residue a l : ℕ) : ℤ) ≡ ((a.val * exponent l : ℕ) : ℤ) [ZMOD (modulus : ℤ)] := by
      exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    have hB : ((residue b l : ℕ) : ℤ) ≡ ((b.val * exponent l : ℕ) : ℤ) [ZMOD (modulus : ℤ)] := by
      exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    have hsmall := hB.sub hA
    rwa [← Nat.cast_sub (Nat.mul_le_mul_right _ hlt.le), ← Nat.sub_mul] at hsmall

end ECDLPPowerCompression
