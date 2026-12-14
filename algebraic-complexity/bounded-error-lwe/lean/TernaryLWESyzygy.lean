import TernaryLWEFiltration

/-! Exactness at the multiplier space, in the associated graded of the
field grid. The two boundary families are lifted before any induction on
the cap. The test only depends on the sample matrix. -/
namespace TernaryLWE
open MvPolynomial SemaevLastFall TernaryLWEFilteredClosure
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype ι]

def act (f : ι → Fn σ F) : (ι → Fn σ F) →ₗ[F] Fn σ F := targetCombination f

theorem act_apply (f a : ι → Fn σ F) : act f a = ∑ i, a i * f i := rfl

theorem act_single [DecidableEq ι] (f : ι → Fn σ F) (i : ι) (u : Fn σ F) :
    act f (Pi.single i u) = u * f i := by
  simp [act_apply, Pi.single_apply, ite_mul]

def window (f : ι → Fn σ F) (k : ℕ) := targetSpan f below k

theorem mem_window (f : ι → Fn σ F) (k : ℕ) (g : Fn σ F) :
    g ∈ window f k ↔ ∃ a : ι → Fn σ F, (∀ i, a i ∈ below k) ∧ act f a = g :=
  mem_targetSpan f below k g

theorem one_term [DecidableEq ι] (f : ι → Fn σ F) (k : ℕ) (i : ι) {x : Fn σ F}
    (hx : x ∈ below k) : x * f i ∈ window f k := by
  refine (mem_window _ _ _).mpr ⟨Pi.single i x, ?_, act_single ..⟩
  intro j
  by_cases h : j = i
  · simpa [h]
  · simp [h]

variable [Fintype σ] [DecidableEq ι]

def low (A : ι → σ → F) (b : ι → F) : ι → Fn σ F := fun i => cubic (A i) (b i)

/-- The generators of the boundary space at multiplier degree k, including
the lower filtered piece. Factors multiplying a column are also filtered. -/
inductive Boundary (A : ι → σ → F) (t k : ℕ) : (ι → Fn σ F) → Prop where
  | lower (a : ι → Fn σ F) (h : ∀ i, a i ∈ below k) : Boundary A t k a
  | pair (i j : ι) (u : Fn σ F) (h : u ∈ below (k+1-3)) :
    Boundary A t k (Pi.single i (u * lead (A j)) - Pi.single j (u * lead (A i)))
  | field (i : ι) (u : Fn σ F) (h : u ∈ below (k+1-2*t)) :
    Boundary A t k (Pi.single i (u * values (form (A i) ^ (2*t))))

/-- The kernel inclusion in degree k+3 of the truncated leading cubic
complex. Only the degree k part of a multiplier tuple is tested. -/
def ExactAt (A : ι → σ → F) (t k : ℕ) : Prop :=
  ∀ a : ι → Fn σ F, (∀ i, a i ∈ below (k+1)) →
    act (lead ∘ A) a ∈ below (k+3) →
    a ∈ Submodule.span F {u | Boundary A t k u}

def ExactThrough (A : ι → σ → F) (t D : ℕ) := ∀ k, k+3 ≤ D → ExactAt A t k

variable [Fintype F]

theorem boundary_lift (A : ι → σ → F) (b : ι → F) {t : ℕ}
    (hq : Fintype.card F = 2*t+3) (k : ℕ) :
    Submodule.span F {u | Boundary A t k u} ≤
      (window (low A b) k).comap (act (low A b)) := by
  apply Submodule.span_le.mpr
  intro a ha
  change act (low A b) a ∈ window (low A b) k
  change Boundary _ _ _ _ at ha
  cases ha with
  | lower a h => exact (mem_window _ _ _).mpr ⟨a,h,rfl⟩
  | pair i j u h =>
    rw [map_sub, act_single, act_single]
    by_cases small : k+1 < 3
    · have zero : u = 0 := by simpa [below, show k+1-3 = 0 by omega] using h
      simp [zero]
    have delta (x : ι) : u * (lead (A x) - low A b x) ∈ below k :=
      below_mul h (cubic_delta _ _) (by omega)
    rw [show u * lead (A j) * low A b i - u * lead (A i) * low A b j =
          u * (lead (A j) - low A b j) * low A b i -
          u * (lead (A i) - low A b i) * low A b j by ring]
    exact Submodule.sub_mem _ (one_term _ _ i (delta j)) (one_term _ _ j (delta i))
  | field i u h =>
    rw [act_single]
    by_cases small : k+1 < 2*t
    · have zero : u = 0 := by simpa [below, show k+1-2*t = 0 by omega] using h
      simp [zero]
    have hzero : values (annihilator (A i) (b i) t) * low A b i = 0 :=
      annihilator_zero _ _ hq
    have hu := below_mul (n := k) h (annihilator_delta (A i) (b i) t) (by omega)
    simpa only [mul_sub, sub_mul, mul_assoc, hzero, mul_zero, sub_zero]
      using one_term (low A b) k i hu

theorem lower_window (A : ι → σ → F) (b : ι → F) {t k : ℕ}
    (hq : Fintype.card F = 2*t+3) (hex : ExactAt A t k)
    {g : Fn σ F} (hg : g ∈ window (low A b) (k+1)) (hsmall : g ∈ below (k+3)) :
    g ∈ window (low A b) k := by
  obtain ⟨a,ha,rfl⟩ := (mem_window _ _ _).mp hg
  apply boundary_lift A b hq k
  apply hex a ha
  have delta : act (lead ∘ A) a - act (low A b) a ∈ below (k+3) := by
    rw [act_apply, act_apply, ← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    rw [← mul_sub]
    exact below_mul (ha i) (cubic_delta _ _) (by omega)
  simpa only [sub_add_cancel] using Submodule.add_mem _ delta hsmall

theorem descend (A : ι → σ → F) (b : ι → F) {t D : ℕ}
    (hq : Fintype.card F = 2*t+3) (hex : ExactThrough A t D)
    {g : Fn σ F} {k d : ℕ} (hD : k+2 ≤ D)
    (hg : g ∈ window (low A b) k) (hd : g ∈ below (d+1)) :
    g ∈ window (low A b) (d-2) := by
  induction k with
  | zero =>
    obtain ⟨a,ha,rfl⟩ := (mem_window _ _ _).mp hg
    have z : a = 0 := funext fun i => by simpa [below] using ha i
    simp [z]
  | succ k ih =>
    by_cases less : k+1 ≤ d-2
    · obtain ⟨a,ha,rfl⟩ := (mem_window _ _ _).mp hg
      exact (mem_window _ _ _).mpr ⟨a,fun i => below_mono less (ha i),rfl⟩
    exact ih (by omega) (lower_window A b hq (hex k (by omega)) hg (below_mono (by omega) hd))

end
end TernaryLWE
