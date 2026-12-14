import TernaryLWEChange
import TernaryLWESampling

/-! Lift a singular coefficient packing by a one-parameter perturbation.
The packing operator obeys L² = θ L. Away from two parameters L + zI
is invertible. Test all grades on the full ambient number of variables. -/
namespace TernaryLWE.Ext
open MvPolynomial
open scoped Classical
noncomputable section

variable {K σ ι Y Z : Type} [Field K]

theorem subst_degree (p : MvPolynomial Y K) (f : Y → MvPolynomial Z K)
    (df : ∀ i, (f i).totalDegree ≤ 1) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← support_sum_monomial_coeff p,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial,algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add,Finsupp.prod]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hm)
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (df i)).trans (by simp))

theorem eval_subst (p : MvPolynomial Y K) (f : Y → MvPolynomial Z K) (z : Z → K) :
    eval z (aeval f p) = eval (fun i => eval z (f i)) p := by
  have eq : (aeval z).comp (aeval f) = aeval (fun i => eval z (f i)) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,aeval_eq_eval]
  simpa only [AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun eq p

variable [Fintype K] [DecidableEq K]

theorem hit (p : MvPolynomial (Fin 1) K) (hp : p ≠ 0) (hd : p.totalDegree < Fintype.card K) :
    ∃ z, eval z p ≠ 0 := by
  by_contra! h
  have H := roots_count p hp
  have eq : count (fun x => eval x p = 0) = Fintype.card (Fin 1 → K) := by
    simp [count,h]
  rw [eq] at H
  exact (not_lt_of_ge H) (Nat.mul_lt_mul_of_pos_right hd Fintype.card_pos)

theorem perturb (p : MvPolynomial Y K) (x y : Y → K) (θ : K)
    (hp : eval x p ≠ 0) (hd : p.totalDegree + 2 < Fintype.card K) :
    ∃ z : K, z ≠ 0 ∧ θ+z ≠ 0 ∧ eval (fun i => x i + z*y i) p ≠ 0 := by
  let f : Y → MvPolynomial (Fin 1) K := fun i => C (x i) + X 0 * C (y i)
  have he (z : Fin 1 → K) : eval z (aeval f p) = eval (fun i => x i + z 0 * y i) p := by
    rw [eval_subst]; simp [f]
  have np : aeval f p ≠ 0 := by
    intro h
    have := he 0
    simp [h] at this
    exact hp this.symm
  have nl : (C θ + X (0 : Fin 1) : MvPolynomial _ K) ≠ 0 := by
    intro h
    have h0 := congrArg (eval (fun _ => 1-θ)) h
    simp at h0
  have df : (aeval f p).totalDegree ≤ p.totalDegree :=
    subst_degree _ _ (fun i => (totalDegree_add _ _).trans
      (max_le (by simp) ((totalDegree_mul _ _).trans (by simp))))
  have dl : (C θ + X (0 : Fin 1) : MvPolynomial _ K).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by simp)
  have de : ((aeval f p) * X 0 * (C θ + X 0)).totalDegree < Fintype.card K :=
    (totalDegree_mul _ _).trans_lt ((Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add df (totalDegree_X _).le)) dl).trans_lt hd)
  obtain ⟨z,hz⟩ := hit _ (mul_ne_zero (mul_ne_zero np (X_ne_zero _)) nl) de
  rw [map_mul,map_mul,map_add,eval_C,eval_X,he] at hz
  exact ⟨z 0, right_ne_zero_of_mul (left_ne_zero_of_mul hz),right_ne_zero_of_mul hz,
    left_ne_zero_of_mul (left_ne_zero_of_mul hz)⟩

variable [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] [DecidableEq K] in
theorem invertible_shift (L : (σ → K) →ₗ[K] (σ → K)) (θ : K)
    (scaled : ∀ u, L (L u) = θ • L u) (z : K) (hz : z ≠ 0) (hs : θ+z ≠ 0) :
    ∃ E : (σ → K) ≃ₗ[K] (σ → K), ∀ u, E u = L u + z • u := by
  classical
  let M := L + z • LinearMap.id
  have hi : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro a ha
    change L a + z • a = 0 at ha
    have eq := congrArg L ha
    rw [map_add,scaled,map_smul,← add_smul,map_zero] at eq
    have zero := (smul_eq_zero.mp eq).resolve_left hs
    rw [zero,zero_add] at ha
    exact (smul_eq_zero.mp ha).resolve_left hz
  exact ⟨LinearEquiv.ofBijective M ⟨hi,Finite.surjective_of_injective hi⟩,fun _ => rfl⟩

variable (F : Type) [Field F] [Fintype F] [Algebra F K] [ExpChar K (Fintype.card F)]
    [Fintype ι] [DecidableEq ι] {t D : ℕ}

theorem lift_packed (L : (σ → K) →ₗ[K] (σ → K)) (θ : K)
    (scaled : ∀ u, L (L u) = θ • L u) (P : MvPolynomial (ι × σ) K)
    (hd : P.totalDegree + 2 < Fintype.card K)
    (pass : ∀ x, eval x P ≠ 0 → Through F (array x) t D)
    (A : ι → σ → F) (hp : eval (Function.uncurry (L ∘ liftRows K A)) P ≠ 0) :
    ExactThrough A t D := by
  obtain ⟨z,hz,hs,h⟩ := perturb P _ (Function.uncurry (liftRows K A)) θ hp hd
  obtain ⟨E,he⟩ := invertible_shift L θ scaled z hz hs
  have good : Through F (E ∘ liftRows K A) t D := by
    have step := pass _ h
    rw [show (E ∘ liftRows K A) = (fun i j => L (liftRows K A i) j + z * liftRows K A i j) by
      ext i j; simp [he]]
    exact step
  intro k hk
  exact descend_exact A (exact_of_change F E _ (good k hk))

end
end TernaryLWE.Ext
