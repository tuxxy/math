import TernaryLWEGradeGuard

/-! A single determinant polynomial for all required grades. The use
of padded words gives (n+1)^D as a simple dimension bound. -/
namespace TernaryLWE.Ext
open MvPolynomial
open scoped Classical
noncomputable section

variable (F : Type) {K σ ι : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype σ] [Fintype ι] [DecidableEq ι]
  {k t D : ℕ}

def letter (K : Type) [Field K] : Option σ → MvPolynomial σ K
  | none => 1
  | some i => X i

def word (K : Type) [Field K] [Algebra F K] (u : Fin k → Option σ) : Grid F σ K :=
  vals F (∏ j, letter K (u j))

omit [Fintype K] [Fintype σ] in
theorem words_span : (level F (k+1) : Submodule K (Grid F σ K)) ≤
    Submodule.span K (Set.range (word F K (σ := σ) (k := k))) := by
  intro u hu
  rcases mem_level.mp hu with rfl | ⟨p,hp,rfl⟩
  · exact Submodule.zero_mem _
  rw [← support_sum_monomial_coeff p,map_sum]
  apply Submodule.sum_mem
  intro m hm
  have rep : ∀ l, (monomial m (p.coeff m)).totalDegree ≤ l →
      ∃ (c : K) (w : Fin l → Option σ), vals F (monomial m (p.coeff m)) = c • word F K w := by
    refine MvPolynomial.induction_on_monomial (motive := fun q : MvPolynomial σ K =>
      ∀ l, q.totalDegree ≤ l → ∃ (c : K) (w : Fin l → Option σ),
        vals F q = c • word F K w) ?_ ?_ _ _
    · intro c l _
      refine ⟨c,fun _ => none,?_⟩
      ext x; simp [word,letter]
    · intro q j ih l hl
      by_cases z : q = 0
      · exact ⟨0,fun _ => none,by simp [z]⟩
      rw [totalDegree_mul_of_isDomain z (X_ne_zero _),totalDegree_X] at hl
      cases l with
      | zero => omega
      | succ l =>
        obtain ⟨c,w,hw⟩ := ih l (by omega)
        refine ⟨c,Fin.cons (some j) w,?_⟩
        rw [map_mul,hw,smul_mul_assoc]
        simp only [word,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,letter,map_mul,mul_comm]
  obtain ⟨c,w,hw⟩ := rep k ((totalDegree_monomial_le _ _).trans
    ((le_totalDegree hm).trans (Nat.le_of_lt_succ hp)))
  rw [hw]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self w))

omit [Fintype K] in
variable [Fintype F] in
theorem below_dimension :
    Module.finrank K (level F (k+1) : Submodule K (Grid F σ K)) ≤ (Fintype.card σ+1)^k := by
  let f := word F K (σ := σ) (k := k)
  apply (Submodule.finrank_mono (words_span F)).trans
  apply (finrank_span_le_card (Set.range f)).trans
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le f).trans (by simp)

omit [Fintype K] [DecidableEq ι] in
variable [Fintype F] in
theorem mult_dimension :
    Module.finrank K (multSpace F K σ ι k) ≤ Fintype.card ι * (Fintype.card σ+1)^k := by
  let m := (level F (k+1) : Submodule K (Grid F σ K))
  let embed : multSpace F K σ ι k →ₗ[K] (ι → m) := {
    toFun := fun a i => ⟨a.val i,a.property i (Set.mem_univ _)⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have inj : Function.Injective embed := by
    intro a b h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  apply (LinearMap.finrank_le_finrank_of_injective inj).trans
  rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_left _ (below_dimension F)

variable [Fintype F] [ExpChar K (Fintype.card F)] in
/-- All grades at once, with value 1 at the supplied witness. -/
theorem all_guard (A : ι → σ → K) (hq : Fintype.card F = 2*t+3) (good : Through F A t D) :
    ∃ P : MvPolynomial (ι × σ) K, eval (Function.uncurry A) P = 1 ∧
      P.totalDegree ≤ D * (Fintype.card ι * (Fintype.card σ+1)^D * Fintype.card F) ∧
      ∀ x, eval x P ≠ 0 → Through F (array x) t D := by
  choose P hP deg pass using fun i : Fin (D-2) =>
    grade_guard F A hq (good i.val (by omega))
  refine ⟨∏ i, P i, by simp [hP],?_,?_⟩
  · apply (totalDegree_finsetProd _ P).trans
    apply (Finset.sum_le_sum (s := Finset.univ) (g := fun _ =>
      Fintype.card ι * (Fintype.card σ+1)^D * Fintype.card F) (fun i _ =>
        (deg i).trans (Nat.mul_le_mul_right _ ((mult_dimension F).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))))).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro x hx k hk
    rw [map_prod] at hx
    exact pass ⟨k,by omega⟩ x ((Finset.prod_ne_zero_iff.mp hx) _ (Finset.mem_univ _))

end
end TernaryLWE.Ext

