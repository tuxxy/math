import TernaryLWEDeterminant

/-! Exact finite-field sampling and the determinant estimate. The matrix
family, one specialization, and the implication back to the original
leading cubic complex are explicit hypotheses of the final result. -/
namespace TernaryLWE
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K Ω Z : Type} [Field F] [Field K]
  [Fintype K] [DecidableEq K] [Fintype Ω] [Fintype Z] {n : ℕ}

theorem roots_count (P : MvPolynomial (Fin n) K) (hp : P ≠ 0) :
    Fintype.card K * count (fun x => eval x P = 0) ≤
      P.totalDegree * Fintype.card (Fin n → K) := by
  have bound := schwartz_zippel_totalDegree hp (Finset.univ : Finset K)
  rw [Fintype.piFinset_univ] at bound
  simp only [Finset.card_univ] at bound
  have pos : (0 : ℚ≥0) < Fintype.card K := by positivity
  have h := (div_le_div_iff₀ (pow_pos pos n) pos).mp bound
  rw [count_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin,
    mul_comm]
  exact_mod_cast h

theorem packed_count (e : Ω ≃ (Fin n → K) × Z) (bad : Ω → Prop)
    (P : MvPolynomial (Fin n) K) (hp : P ≠ 0)
    (forces : ∀ a, bad a → eval (e a).1 P = 0) :
    Fintype.card K * count bad ≤ P.totalDegree * Fintype.card Ω := by
  have hi : count bad ≤ count (fun x => eval x P = 0) * Fintype.card Z := by
    rw [count_eq, count_eq, ← Nat.card_eq_fintype_card (α := Z), ← Nat.card_prod]
    let out := {x : Fin n → K // eval x P = 0} × Z
    let f : {a // bad a} → out := fun a => (⟨(e a.val).1, forces _ a.property⟩,(e a.val).2)
    apply Nat.card_le_card_of_injective f
    intro a b h
    exact Subtype.ext (e.injective (Prod.ext (congrArg (fun z : out => z.1.val) h)
      (congrArg (fun z : out => z.2) h)))
  apply (Nat.mul_le_mul_left _ hi).trans
  rw [Fintype.card_congr e, Fintype.card_prod, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (roots_count P hp)

variable {σ ι τ ρ : Type} [Fintype σ] [Fintype ι] [Fintype τ] [Fintype ρ]
  [DecidableEq σ] [DecidableEq ι] [DecidableEq ρ] [Fintype F] [Algebra F K]

/-- Group b coordinates per variable using an extension-field basis.
The second component retains all unused coordinates, so this is a
bijection of the entire sample space. -/
def packRows {b : ℕ} (slots : (τ × Fin b) ⊕ ρ ≃ σ) (basis : Module.Basis (Fin b) F K)
    (labels : Fin n ≃ ι × τ) :
    (ι → σ → F) ≃ (Fin n → K) × (ι → ρ → F) :=
  let split := (Equiv.arrowCongr slots.symm (Equiv.refl F)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  let cvt := (Equiv.curry τ (Fin b) F).trans
    (Equiv.piCongrRight (fun _ => basis.equivFun.symm.toEquiv))
  let row := split.trans (Equiv.prodCongr cvt (Equiv.refl _))
  let splitAll := (Equiv.piCongrRight (fun _ : ι => row)).trans
    (Equiv.arrowProdEquivProdArrow ι (fun _ => τ → K) (fun _ => ρ → F))
  let flat := (Equiv.curry ι τ K).symm.trans (Equiv.arrowCongr labels.symm (Equiv.refl K))
  splitAll.trans (Equiv.prodCongr flat (Equiv.refl _))

omit [Fintype σ] [Fintype ι] [Fintype τ] [Fintype ρ] [DecidableEq σ] [DecidableEq ι]
  [DecidableEq ρ] [Fintype F] [Fintype K] [DecidableEq K] in
theorem packRows_apply {b : ℕ} (slots : (τ × Fin b) ⊕ ρ ≃ σ) (basis : Module.Basis (Fin b) F K)
    (labels : Fin n ≃ ι × τ) (A : ι → σ → F) (i : Fin n) :
    (packRows slots basis labels A).1 i =
      ∑ j : Fin b, A (labels i).1 (slots (.inl ((labels i).2,j))) • basis j :=
  basis.equivFun_symm_apply _

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq L]
local notation "Pol" => MvPolynomial (Fin n) K

omit [DecidableEq K] in
theorem field_card {b : ℕ} (basis : Module.Basis (Fin b) F K) :
    Fintype.card K = Fintype.card F ^ b := by
  rw [Fintype.card_congr basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]

omit [Fintype τ] in
/-- The probability estimate in the growing-degree note, for a given
specialization test. A block diagonal family may test all grades at once. -/
theorem exactness_count {b : ℕ} (slots : (τ × Fin b) ⊕ ρ ≃ σ)
    (basis : Module.Basis (Fin b) F K) (labels : Fin n ≃ ι × τ)
    (t D : ℕ)
    (f : Matrix J I Pol) (g : Matrix I L Pol)
    (df : ∀ i j, (f i j).totalDegree ≤ Fintype.card F)
    (dg : ∀ i j, (g i j).totalDegree ≤ Fintype.card F)
    (zero : ∀ x, f.map (eval x) * g.map (eval x) = 0)
    (x₀ : Fin n → K) (hex : Middle (f.map (eval x₀)) (g.map (eval x₀)))
    (transfer : ∀ A : ι → σ → F, let x := (packRows slots basis labels A).1
      Middle (f.map (eval x)) (g.map (eval x)) → ExactThrough A t D) :
    Fintype.card F ^ b * count (fun A : ι → σ → F => ¬ExactThrough A t D) ≤
      (Fintype.card I * Fintype.card F) * Fintype.card (ι → σ → F) := by
  obtain ⟨P,hP,hd,good⟩ := determinant_guard f g _ df dg zero x₀ hex
  rw [← field_card basis]
  apply le_trans _ (Nat.mul_le_mul_right _ hd)
  apply packed_count (packRows slots basis labels) _ P hP
  intro A h
  by_contra hn
  exact h (transfer A (good _ hn))

end
end TernaryLWE
