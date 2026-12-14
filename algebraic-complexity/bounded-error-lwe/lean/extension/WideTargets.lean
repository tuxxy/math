import WideCollision

/-! Exact grid interpolation ensures that each claimed hard target
really has a polynomial-calculus proof. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype σ] [Fintype τ]


variable [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι] [DecidableEq σ]

def ceiling (F σ : Type) [Fintype F] [Fintype σ] :=
  Fintype.card σ * (Fintype.card F - 1) + Fintype.card F

theorem derive (A : ι → σ → F) (b : ι → F) (E : ι → Finset F) (S : σ → Finset F)
    (p : MvPolynomial σ F) (h : ∀ x, Allowed A b E S x → eval x p = 0) :
    p ∈ cappedSpace (system A b E S) (max (ceiling F σ) p.totalDegree) := by
  let f : ι ⊕ σ → MvPolynomial σ F := Sum.elim (fun i => input (A i) (b i) (E i))
      (fun j => gridEquation (S j) j)
  have ex (x : σ → F) : ∃ w : ι ⊕ σ → F, ∑ i, w i * eval x (f i) = eval x p := by
    by_cases hz : ∀ i, eval x (f i) = 0
    · have allowed : Allowed A b E S x := by
        constructor
        · intro i
          have ok := (input_iff _ _ _ _).mp (hz (.inl i))
          simpa [form,response] using ok
        intro j
        have hj : eval x (gridEquation (S j) j) = 0 := hz (.inr j)
        simpa [gridEquation,Finset.prod_eq_zero_iff,sub_eq_zero] using hj
      exact ⟨0,by simp [h x allowed]⟩
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    exact ⟨Pi.single i (eval x p / eval x (f i)), by
      simp [Pi.single_apply,ite_mul,div_mul_cancel₀ _ hi]⟩
  choose w hw using ex
  let a := fun i => gridInterpolant (Finset.univ : Finset F)
      (fun x : σ → ↥(Finset.univ : Finset F) => w (fun j => (x j).val) i)
  have ha (x : σ → F) (i : ι ⊕ σ) : eval x (a i) = w x i :=
    eval_gridInterpolant _ _ (fun j => ⟨x j,Finset.mem_univ _⟩)
  let d := max (ceiling F σ) p.totalDegree
  have hd : Fintype.card F ≤ d := by unfold d ceiling; omega
  have term : ∑ i, a i * f i ∈ cappedSpace (system A b E S) d := by
    apply Submodule.sum_mem
    intro i _
    have seed : f i ∈ system A b E S := by
      cases i with
      | inl i => exact Or.inl (Or.inl ⟨i,rfl⟩)
      | inr j => exact Or.inl (Or.inr ⟨j,rfl⟩)
    have lim : (f i).totalDegree ≤ Fintype.card F := by
      cases i with
      | inl i => exact (input_degree _ _ _).trans (Finset.card_le_univ _)
      | inr j => exact (totalDegree_gridEquation_le _ _).trans (Finset.card_le_univ _)
    apply mul_mem_cappedSpace (mem_cappedSpace_of_input seed (lim.trans hd))
    apply (totalDegree_mul _ _).trans
    apply le_trans _ (le_max_left _ _)
    have deg : (a i).totalDegree ≤ Fintype.card σ * (Fintype.card F - 1) := by
      unfold a
      apply (totalDegree_gridInterpolant_le _ _).trans
      rw [Finset.card_univ]
    exact Nat.add_le_add deg lim
  have corr : p - ∑ i, a i * f i ∈ cappedSpace (system A b E S) d := by
    apply mem_cappedSpace_of_eval_grid_eq_zero Finset.univ Finset.univ_nonempty
      (fun j => Or.inr ⟨j,rfl⟩) (by rwa [Finset.card_univ])
    · exact (totalDegree_sub _ _).trans (max_le (le_max_right _ _)
        (totalDegree_le_of_mem_cappedSpace term))
    intro x _
    simp only [map_sub,map_sum,map_mul,ha,hw,sub_self]
  simpa only [sub_add_cancel] using Submodule.add_mem _ corr term

variable {n D : ℕ}

def HardTarget (I : Set (MvPolynomial (Fin n) F)) (D : ℕ)
    (p : MvPolynomial (Fin n) F) : Prop :=
  p ∈ Ideal.span I ∧ p ∉ cappedSpace I D ∧ (∃ ys, Script I ys ∧ p ∈ ys) ∧
  ∀ ys, Script I ys → p ∈ ys → 2^((D+1)/2-3) ≤ size ys

variable {A : ι → Fin n → F} {E : ι → Finset F} {S : Fin n → Finset F}

theorem hard_target (good : Guarantees A D) (b : ι → F)
    (he : ∀ i, ternary F ⊆ E i) (hs : ∀ j, ternary F ⊆ S j)
    (p : MvPolynomial (Fin n) F) (nz : p ≠ 0) (low : p.totalDegree ≤ 2)
    (van : ∀ x, Allowed A b E S x → eval x p = 0) : HardTarget (system A b E S) D p := by
  have mem := derive A b E S p van
  obtain ⟨ys,proof,_,appears,_⟩ := Four.compress nz mem
  exact ⟨cappedSpace_le_ideal _ _ mem,fun h => nz (good.degree b E S he hs _ h low),
    ⟨ys,proof,appears⟩,fun zs v hp => (good.expanded b E S he hs zs p v hp nz low).2⟩

theorem inconsistent (good : Guarantees A D) (b : ι → F)
    (he : ∀ i, ternary F ⊆ E i) (hs : ∀ j, ternary F ⊆ S j)
    (empty : ∀ x, ¬Allowed A b E S x) :
    HardTarget (system A b E S) D 1 :=
  hard_target good b he hs 1 one_ne_zero (by simp) (fun x hx => (empty x hx).elim)

theorem planted (good : Guarantees A D) {W : Finset F} (clean : ¬CollisionWide W A)
    (he : ∀ i, ternary F ⊆ E i) (hs : ∀ j, ternary F ⊆ S j) (within : Within W E)
    (secret : Fin n → F) (err : ι → F) (sec : ∀ j, secret j ∈ S j) (noise : ∀ i, err i ∈ E i) :
    let b := offsets A secret err
    Allowed A b E S secret ∧ (∀ x, Allowed A b E S x → x = secret) ∧
      ∀ j, HardTarget (system A b E S) D (X j - C (secret j)) := by
  have ok := planted_allowed A sec noise
  refine ⟨ok,fun _ hx => unique_wide clean within hx ok,fun j => ?_⟩
  apply hard_target good _ he hs
  · intro h
    have e := congrArg MvPolynomial.totalDegree (sub_eq_zero.mp h)
    simp at e
  · exact (totalDegree_sub _ _).trans (by simp)
  intro x hx
  simp [unique_wide clean within hx ok]

end
end TernaryLWE.Extension.Wide
