import TernaryLWEFinite

/-! Elementary estimates for the sparse witness. All inequalities are
over the natural numbers, including the factorial estimate. -/
namespace TernaryLWE
open Finset
noncomputable section

theorem factorial_lower (s : ℕ) : s^s ≤ 4^s * s.factorial := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos s)
  calc
    _ ≤ s.factorial * (s+1)^s := by gcongr; omega
    _ ≤ (s+s).factorial := Nat.factorial_mul_pow_le_factorial
    _ = (s+s).choose s * s.factorial * s.factorial := by
      simpa using (Nat.choose_mul_factorial_mul_factorial (n := s+s) (k := s) (by omega)).symm
    _ ≤ 2^(s+s) * s.factorial * s.factorial := by gcongr; exact Nat.choose_le_two_pow _ _
    _ = _ := by rw [show 4 = 2^2 by decide, ← pow_mul, two_mul]; ring

theorem small_choose (x s : ℕ) : x.choose s * s^s ≤ (4*x)^s := by
  calc
    _ ≤ x.choose s * (4^s * s.factorial) := Nat.mul_le_mul_left _ (factorial_lower s)
    _ = 4^s * (s.factorial * x.choose s) := by ring
    _ ≤ 4^s * x^s := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = _ := (mul_pow ..).symm

theorem choose_ratio {m u : ℕ} (mu : m ≤ u) (s : ℕ) :
    m.choose s * u^s ≤ u.choose s * m^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0 < s+1 by omega)
    have h : (m-s)*u ≤ (u-s)*m := by
      by_cases sm : m ≤ s
      · simp [Nat.sub_eq_zero_of_le sm]
      rw [Nat.sub_mul,Nat.sub_mul,mul_comm m u]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left s mu) _
    calc
      _ = (m.choose (s+1) * (s+1)) * u^s * u := by ring
      _ = (m.choose s * u^s) * ((m-s)*u) := by rw [Nat.choose_succ_right_eq]; ring
      _ ≤ (u.choose s * m^s) * ((u-s)*m) := Nat.mul_le_mul ih h
      _ = (u.choose s * (u-s)) * m^s * m := by ring
      _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

theorem union_small {J x s m u : ℕ} (js : J < 2^s) (xs : 8*x*m ≤ u*s)
    (sm : s ≤ m) (mu : m ≤ u) (hs : 0 < s) :
    J * (x.choose s * (u-s).choose (m-s)) < u.choose m := by
  have pos := Nat.choose_pos (sm.trans mu)
  have bound : 2^s * x.choose s * m.choose s ≤ u.choose s := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < u^s * s^s by
      have : 0 < u := by omega
      positivity)
    calc
      _ = (2^s * (x.choose s * s^s)) * (m.choose s * u^s) := by ring
      _ ≤ (2^s * (4*x)^s) * (u.choose s * m^s) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (small_choose _ _)) (choose_ratio mu s)
      _ = u.choose s * (8*x*m)^s := by
        rw [show 8*x*m = 2*(4*x)*m by ring,mul_pow (2*(4*x)) m,mul_pow 2 (4*x)]
        ring
      _ ≤ u.choose s * (u*s)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xs _)
      _ = _ := by rw [mul_pow]
  have strict : J * x.choose s * m.choose s < u.choose s := by
    by_cases h : x.choose s = 0
    · simpa [h] using pos
    have := Nat.choose_pos sm
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right js
      (Nat.pos_of_ne_zero h)) this).trans_le bound
  apply Nat.lt_of_mul_lt_mul_right (a := m.choose s)
  calc
    _ = (J * x.choose s * m.choose s) * (u-s).choose (m-s) := by ring
    _ < u.choose s * (u-s).choose (m-s) :=
      Nat.mul_lt_mul_of_pos_right strict (Nat.choose_pos (Nat.sub_le_sub_right mu s))
    _ = _ := (Nat.choose_mul sm).symm

open scoped Classical in
theorem blocks_card (β : Type) [Fintype β] [DecidableEq β] (D : ℕ) :
    (blocks β D).card ≤ (Fintype.card β + 1)^D := by
  let code := fun f : Fin D → Option β => Finset.univ.filter fun j => ∃ i, f i = some j
  have inc : blocks β D ⊆ Finset.univ.image code := by
    intro T ht
    have dt := (mem_filter.mp ht).2
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥T ≤ Fintype.card (Fin D) by simpa using dt)
    let f := fun i : Fin D => if h : ∃ j, e j = i then some h.choose.val else none
    refine mem_image.mpr ⟨f,mem_univ _,?_⟩
    ext j
    simp only [code,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      unfold f at hi
      split at hi
      · rename_i h
        rw [← Option.some.inj hi]
        exact h.choose.property
      · contradiction
    · intro hj
      let y : ↥T := ⟨j,hj⟩
      have ex : ∃ v, e v = e y := ⟨_,rfl⟩
      exact ⟨e y,by unfold f; rw [dite_eq_left ex,e.injective ex.choose_spec]⟩
  exact (card_le_card inc).trans (card_image_le.trans (by simp))

end
end TernaryLWE
