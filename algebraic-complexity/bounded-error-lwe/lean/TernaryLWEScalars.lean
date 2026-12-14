import TernaryLWEAllGrades
import TernaryLWEInternal

/-! Extend and descend exactness on the same grid by applying coordinate
functionals of the extension field to the entries of the complex. -/
namespace TernaryLWE.Ext
open MvPolynomial
noncomputable section

variable {F K σ ι : Type} [Field F] [Field K] [Algebra F K] {k t : ℕ}

def up (K : Type) [Field K] [Algebra F K] : Fn σ F →ₐ[F] Grid F σ K where
  toFun p x := algebraMap F K (p x)
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_mul' := by intros; ext; simp
  map_add' := by intros; ext; simp
  commutes' := by intro c; ext; simp

def down (φ : K →ₗ[F] F) : Grid F σ K →ₗ[F] Fn σ F where
  toFun p x := φ (p x)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem down_mul (φ : K →ₗ[F] F) (p : Grid F σ K) (g : Fn σ F) :
    down φ (p * up K g) = down φ p * g := by
  ext x
  change φ (p x * algebraMap F K (g x)) = φ (p x) * g x
  rw [mul_comm, ← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem down_level (φ : K →ₗ[F] F) {p : Grid F σ K} (hp : p ∈ level F k) :
    down φ p ∈ below k := by
  rcases mem_level.mp hp with rfl | ⟨q,hq,rfl⟩
  · simp
  rw [← support_sum_monomial_coeff q,map_sum,map_sum]
  apply Submodule.sum_mem
  intro m hm
  have eq : down φ (vals F (monomial m (q.coeff m))) = values (monomial m (φ (q.coeff m))) := by
    ext x
    change φ (vals F _ x) = _
    simp only [vals_at,values_at,eval_monomial,Function.comp_apply,Finsupp.prod,
      ← map_pow, ← map_prod]
    rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rw [eq]
  exact below_values ((totalDegree_monomial_le _ _).trans_lt ((le_totalDegree hm).trans_lt hq))

theorem up_level (K : Type) [Field K] [Algebra F K] {p : Fn σ F} (hp : p ∈ below k) :
    up K p ∈ level F k := by
  rcases mem_below.mp hp with rfl | ⟨q,hq,rfl⟩
  · simp
  rw [← support_sum_monomial_coeff q,map_sum,map_sum]
  apply Submodule.sum_mem
  intro m hm
  have eq : up K (values (monomial m (q.coeff m))) =
      vals F (monomial m (algebraMap F K (q.coeff m))) := by
    ext x
    change algebraMap F K (values _ x) = _
    simp only [vals_at,values_at,eval_monomial,Function.comp_apply,Finsupp.prod,map_mul,
      map_pow,map_prod]
  rw [eq]
  exact level_vals ((totalDegree_monomial_le _ _).trans_lt ((le_totalDegree hm).trans_lt hq))

def liftRows (K : Type) [Field K] [Algebra F K] (A : ι → σ → F) : ι → σ → K :=
  fun i j => algebraMap F K (A i j)

variable [Fintype σ]

theorem up_ax (K : Type) [Field K] [Algebra F K] (A : ι → σ → F) (i : ι) :
    ax F (liftRows K A i) = up K (axis (A i)) := by
  ext x
  change vals F _ x = algebraMap F K (values _ x)
  simp [form,liftRows]

theorem up_top (K : Type) [Field K] [Algebra F K] (A : ι → σ → F) (i : ι) :
    top F (liftRows K A i) = up K (lead (A i)) := by
  rw [top,up_ax,lead_eq,map_pow]

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem down_action (φ : K →ₗ[F] F) (A : ι → σ → F) (a : ι → Grid F σ K) :
    down φ (action F (liftRows K A) a) = act (lead ∘ A) (fun i => down φ (a i)) := by
  simp only [action_apply,act_apply,map_sum,up_top,down_mul,Function.comp_apply]

omit [DecidableEq ι] in
theorem up_action (K : Type) [Field K] [Algebra F K] (A : ι → σ → F) (a : ι → Fn σ F) :
    up K (act (lead ∘ A) a) = action F (liftRows K A) (fun i => up K (a i)) := by
  simp only [action_apply,act_apply,map_sum,up_top,map_mul,Function.comp_apply]

omit [Fintype ι] in
theorem up_cols (K : Type) [Field K] [Algebra F K] (A : ι → σ → F) {a : ι → Fn σ F}
    (ha : a ∈ Submodule.span F {u | Boundary A t k u}) :
    (fun i => up K (a i)) ∈ cols F (liftRows K A) t k := by
  have sing (i : ι) (x : Fn σ F) : (fun j => up K ((Pi.single i x : ι → Fn σ F) j)) =
      (Pi.single i (up K x) : ι → Grid F σ K) := by
    funext j
    by_cases h : j = i <;> simp [h]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · intro u hu
    change Boundary _ _ _ _ at hu
    apply Submodule.subset_span
    cases hu with
    | lower p hp => exact Col.lower _ (fun i => up_level K (hp i))
    | pair i j x hx =>
      have H := Col.pair (F := F) (A := liftRows K A) (t := t) (k := k) i j _ (up_level K hx)
      rw [up_top,up_top,← map_mul,← map_mul,← sing,← sing] at H
      simp only [Pi.sub_apply,map_sub]
      exact H
    | field i x hx =>
      have H := Col.field (F := F) (A := liftRows K A) (t := t) (k := k) i _ (up_level K hx)
      rw [up_ax,← map_pow,← map_mul,← sing] at H
      rw [map_pow]
      exact H
  · simp only [Pi.zero_apply,map_zero]
    exact (cols F (liftRows K A) t k).zero_mem
  · intro x y _ _ hx hy
    simp only [Pi.add_apply,map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    simp only [Pi.smul_apply,map_smul]
    exact
      (cols F (liftRows K A) t k).smul_of_tower_mem c hx

theorem extend_exact {b : ℕ} (B : Module.Basis (Fin b) F K) (A : ι → σ → F)
    (good : ExactAt A t k) : Exact F (liftRows K A) t k := by
  intro a deg cycle
  have step (l : Fin b) : (fun i => up K (down (B.coord l) (a i))) ∈ cols F (liftRows K A) t k := by
    apply up_cols
    apply good _ (fun i => down_level _ (deg i))
    rw [← down_action]
    exact down_level _ cycle
  have eq : a = ∑ l : Fin b, B l • (fun i => up K (down (B.coord l) (a i))) := by
    ext i x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change a i x = ∑ l, B l * algebraMap F K (B.coord l (a i x))
    simpa only [Module.Basis.coord_apply,Algebra.smul_def,mul_comm] using (B.sum_repr (a i x)).symm
  rw [eq]
  exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (step l))


omit [Fintype ι] in
theorem down_cols (A : ι → σ → F) {a : ι → Grid F σ K}
    (ha : a ∈ cols F (liftRows K A) t k) :
    ∀ φ : K →ₗ[F] F, (fun i => down φ (a i)) ∈ Submodule.span F {u | Boundary A t k u} := by
  have sing (φ : K →ₗ[F] F) (i : ι) (x : Grid F σ K) :
      (fun j => down φ ((Pi.single i x : ι → Grid F σ K) j)) =
      (Pi.single i (down φ x) : ι → Fn σ F) := by
    funext j
    by_cases h : j = i <;> simp [h]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · intro u hu φ
    change Col F _ _ _ _ at hu
    apply Submodule.subset_span
    cases hu with
    | lower p hp => exact Boundary.lower _ (fun i => down_level φ (hp i))
    | pair i j x hx =>
      have H := Boundary.pair (A := A) (t := t) (k := k) i j _ (down_level φ hx)
      rw [← down_mul,← down_mul,← sing,← sing] at H
      simp only [Pi.sub_apply,map_sub,up_top]
      exact H
    | field i x hx =>
      rw [sing,up_ax,← map_pow,down_mul]
      have H := Boundary.field (A := A) (k := k) (t := t) i _ (down_level φ hx)
      rw [map_pow] at H
      exact H
  · intro φ
    simp only [Pi.zero_apply,map_zero]
    exact (Submodule.span F {u | Boundary A t k u}).zero_mem
  · intro x y _ _ hx hy φ
    simp only [Pi.add_apply,map_add]
    exact Submodule.add_mem _ (hx φ) (hy φ)
  · intro c x _ hx φ
    exact hx (φ.comp (LinearMap.mulLeft F c))

theorem descend_exact (A : ι → σ → F) (good : Exact F (liftRows K A) t k) :
    ExactAt A t k := by
  intro a deg cycle
  have h := good _ (fun i => up_level K (deg i))
    (by rw [← up_action]; exact up_level K cycle)
  obtain ⟨φ,left⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F K).injective)
  have he : (fun i => down φ (up K (a i))) = a := by
    ext i x
    exact DFunLike.congr_fun left (a i x)
  exact he ▸ down_cols A h φ

end
end TernaryLWE.Ext
