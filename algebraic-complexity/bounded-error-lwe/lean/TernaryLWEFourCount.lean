import TernaryLWECubicSpan

/-! Probability of a failure of cubic spanning on the original matrix.
No assumption on the offsets enters this count. -/
namespace TernaryLWE.Four
open MvPolynomial
open scoped Classical
noncomputable section

def dimension (n : ℕ) := (n+2).choose 3

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
local notation "P" => MvPolynomial (Fin n) F

theorem degree_sum (d : Fin n →₀ ℕ) : Finsupp.degree d = ∑ j, d j := by
  rw [Finsupp.degree_apply]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ h
  exact Finsupp.notMem_support_iff.mp h

/-- Count m independent hits of one cubic. -/
theorem hits (p : P) (h : p.IsHomogeneous 3) (nz : p ≠ 0) :
    Fintype.card F ^ m * count (fun A : Fin m → Fin n → F =>
      ∀ i, eval (A i) p = 0) ≤
    3 ^ m * Fintype.card (Fin m → Fin n → F) := by
  let src := {A : Fin m → Fin n → F // ∀ i, eval (A i) p = 0}
  let roots := {x : Fin n → F // eval x p = 0}
  let f : src → Fin m → roots := fun A i => ⟨A.val i, A.property i⟩
  have inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  have card : count (fun A : Fin m → Fin n → F => ∀ i, eval (A i) p = 0) ≤
      count (fun x => eval x p = 0) ^ m := by
    rw [count_eq, count_eq]
    simpa only [Nat.card_fun,Nat.card_eq_fintype_card (α := Fin m),Fintype.card_fin]
      using Nat.card_le_card_of_injective f inj
  apply (Nat.mul_le_mul_left _ card).trans
  rw [← mul_pow,Fintype.card_fun (α := Fin m),Fintype.card_fin,← mul_pow]
  exact Nat.pow_le_pow_left (by simpa only [h.totalDegree nz] using roots_count p nz) _

theorem positive_count {α : Type} [Fintype α] {p : α → Prop}
    (a : α) (ha : p a) : 1 ≤ count p :=
  Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩

/-- At most q^M tests for M = binomial(n+2,3). -/
theorem span_count :
    Fintype.card F ^ m * count (fun A : Fin m → Fin n → F => ¬Spans A) ≤
    Fintype.card F ^ dimension n * 3 ^ m * Fintype.card (Fin m → Fin n → F) := by
  let T := {p : P // p.IsHomogeneous 3 ∧ p ≠ 0}
  let I := (Finset.univ : Finset (Fin n)).finsuppAntidiag 3
  let code : T → I → F := fun p d => p.val.coeff d.val
  have inject : Function.Injective code := by
    intro p r h
    apply Subtype.ext
    ext d
    by_cases hd : Finsupp.degree d = 3
    · have hI : d ∈ I := Finset.mem_finsuppAntidiag.mpr
        ⟨(degree_sum d).symm.trans hd,Finset.subset_univ _⟩
      exact congrFun h ⟨d,hI⟩
    rw [p.property.1.coeff_eq_zero hd,r.property.1.coeff_eq_zero hd]
  let : Finite T := Finite.of_injective code inject
  let : Fintype T := Fintype.ofFinite T
  have card : Fintype.card T ≤ Fintype.card F ^ dimension n := by
    have e : I.card = dimension n := by
      unfold I dimension
      rw [Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ,Fintype.card_fin]
      rfl
    simpa only [Fintype.card_fun,Fintype.card_coe,e] using Fintype.card_le_of_injective code inject
  let event := fun (A : Fin m → Fin n → F) (p : T) => ∀ i, eval (A i) p.val = 0
  have each : count (fun A : Fin m → Fin n → F => ¬Spans A) ≤
      ∑ A, count (event A) := by
    rw [count_sum]
    apply Finset.sum_le_sum
    intro A _
    by_cases h : Spans A
    · simp [h]
    rw [ite_eq_left h]
    unfold Spans at h
    push Not at h
    obtain ⟨p,hp,row,nz⟩ := h
    exact positive_count (p := event A) ⟨p,hp,nz⟩ row
  rw [count_swap] at each
  apply (Nat.mul_le_mul_left _ each).trans
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun p _ =>
    hits (m := m) p.val p.property.1 p.property.2)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card)

end
end TernaryLWE.Four

