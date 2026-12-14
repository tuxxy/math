import TernaryLWEScalars

/-! Linear changes over K act on the associated graded of the F-grid.
They need not act by substitution on the affine grid itself. -/
namespace TernaryLWE.Ext
open MvPolynomial SemaevLastFall
noncomputable section

variable (F : Type) {σ K : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [DecidableEq K] [Fintype σ] [DecidableEq σ]

def nodes (K : Type) [Field K] [Algebra F K] [DecidableEq K] :=
  Finset.univ.image (algebraMap F K)

theorem nodes_ne : (nodes F K).Nonempty := Finset.univ_nonempty.image _

def interpolate : Grid F σ K →ₗ[K] MvPolynomial σ K where
  toFun p := gridInterpolant (nodes F K) (fun y =>
    p (fun i => Function.invFun (algebraMap F K) (y i).val))
  map_add' := by
    classical
    intros
    simp [gridInterpolant,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    classical
    intros
    simp [gridInterpolant,smul_eq_C_mul,Finset.mul_sum,mul_assoc]

omit [DecidableEq σ] in
theorem interpolate_vals (p : MvPolynomial σ K) :
    interpolate F (vals F p) = gridNormal (nodes F K) p := by
  unfold gridNormal
  have inv (y : ↥(nodes F K)) :
      algebraMap F K (Function.invFun (algebraMap F K) y.val) = y.val :=
    Function.invFun_eq (show y.val ∈ Set.range (algebraMap F K) from
      (Finset.mem_image.mp y.property).imp (fun _ h => h.2))
  change gridInterpolant _ _ = _
  congr 1
  funext y
  rw [vals_at]
  apply congrArg (fun x => eval x p)
  exact funext fun i => inv (y i)

omit [DecidableEq σ] in
theorem vals_interpolate (p : Grid F σ K) : vals F (interpolate F p) = p := by
  funext x
  let y : σ → ↥(nodes F K) := fun j =>
    ⟨algebraMap F K (x j),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let f := fun y : σ → ↥(nodes F K) => p (fun i => Function.invFun (algebraMap F K) (y i).val)
  rw [vals_at]
  change eval (fun j => (y j).val) (gridInterpolant (nodes F K) f) = _
  rw [eval_gridInterpolant]
  exact congrArg p (funext fun j => Function.leftInverse_invFun (algebraMap F K).injective (x j))

omit [DecidableEq σ] in
theorem repr_degree {d : ℕ} {u : Grid F σ K} (hu : u ∈ level F (d+1)) :
    (interpolate F u).totalDegree ≤ d := by
  rcases mem_level.mp hu with rfl | ⟨p,hp,rfl⟩
  · simp
  rw [interpolate_vals]
  exact (totalDegree_gridNormal_le_input _ (nodes_ne F) p).trans (Nat.le_of_lt_succ hp)

omit [Fintype σ] [DecidableEq σ] in
theorem nodes_eq (i : σ) : gridEquation (nodes F K) i =
    (X i : MvPolynomial σ K) ^ Fintype.card F - X i := by
  have h := congrArg (MvPolynomial.map (algebraMap F K)) (field_equation (F := F) i)
  simpa only [gridEquation,nodes, Finset.prod_image (algebraMap F K).injective.injOn,
    map_prod,map_sub,map_pow,map_X,map_C] using h

def pull (E : (σ → K) ≃ₗ[K] (σ → K)) : Grid F σ K →ₗ[K] Grid F σ K :=
  (vals F).toLinearMap.comp ((changeVars E).toLinearMap.comp (interpolate F))

theorem pull_apply (E : (σ → K) ≃ₗ[K] (σ → K)) (u : Grid F σ K) :
    pull F E u = vals F (changeVars E (interpolate F u)) := rfl

theorem pull_level (E : (σ → K) ≃ₗ[K] (σ → K)) {d : ℕ} {u : Grid F σ K}
    (hu : u ∈ level F d) : pull F E u ∈ level F d := by
  cases d with
  | zero =>
    have : u = 0 := by simpa [level] using hu
    simp [this]
  | succ d =>
    exact level_vals (Nat.lt_succ_of_le ((change_le E _).trans (repr_degree F hu)))

variable [ExpChar K (Fintype.card F)]

theorem change_vanishing (E : (σ → K) ≃ₗ[K] (σ → K)) {d : ℕ}
    (p : MvPolynomial σ K) (dp : p.totalDegree ≤ d) (hp : vals F p = 0) :
    vals F (changeVars E p) ∈ level F d := by
  have van (x : σ → K) (hx : ∀ i, x i ∈ nodes F K) : eval x p = 0 := by
    choose y _ eq using fun i => Finset.mem_image.mp (hx i)
    have he : x = algebraMap F K ∘ y := funext fun i => (eq i).symm
    rw [he,← vals_at,hp]; rfl
  obtain ⟨c,budget,eq⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ : σ => nodes F K) (fun _ => nodes_ne F) p van
  rw [eq,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  change vals F (changeVars E (c i * gridEquation (nodes F K) i)) ∈ level F d
  have bd : (c i * gridEquation (nodes F K) i).totalDegree ≤ d := by
    simpa only [gridEquation,mul_comm] using (budget i).trans dp
  rw [nodes_eq] at bd ⊢
  by_cases z : c i = 0
  · simp [z]
  have lt : 1 < Fintype.card F := Fintype.one_lt_card
  have dpow : ((X i : MvPolynomial σ K) ^ Fintype.card F).totalDegree = Fintype.card F := by
    simp
  have lower : ((X i : MvPolynomial σ K) ^ Fintype.card F - X i).totalDegree ≥ Fintype.card F := by
    have := totalDegree_add ((X i : MvPolynomial σ K) ^ Fintype.card F - X i) (X i)
    rw [sub_add_cancel,dpow,totalDegree_X] at this
    omega
  have nz : (X i : MvPolynomial σ K) ^ Fintype.card F - X i ≠ 0 := by
    intro h; rw [h,totalDegree_zero] at lower; omega
  rw [totalDegree_mul_of_isDomain z nz] at bd
  have ce : changeVars E (X i) = form (E (unitRow i)) := aeval_X _ _
  rw [map_mul,map_sub,map_pow,ce,map_mul,map_sub,map_pow]
  let a := E (unitRow i)
  change vals F _ * (ax F a ^ Fintype.card F - ax F a) ∈ level F d
  rw [ax_wrap]
  have one (u : σ → K) : ax F u ∈ level F 2 := by simpa using ax_pow F u 1
  exact level_mul (level_vals (Nat.lt_succ_of_le (change_le E (c i))))
    (Submodule.sub_mem _ (one _) (one _)) (by omega)

theorem pull_vals (E : (σ → K) ≃ₗ[K] (σ → K)) {d : ℕ} {p : MvPolynomial σ K}
    (dp : p.totalDegree ≤ d) :
    pull F E (vals F p) - vals F (changeVars E p) ∈ level F d := by
  rw [pull_apply,← map_sub,← map_sub]
  exact change_vanishing F E _ ((totalDegree_sub _ _).trans
    (max_le (repr_degree F (level_vals (Nat.lt_succ_of_le dp))) dp))
    (by rw [map_sub,vals_interpolate,sub_self])

end
end TernaryLWE.Ext
