import TernaryLWEProofSize
import TernaryLWEBooleanTransfer

/-! Literal ternary-error inputs and restriction of an expanded proof.
The cost argument only needs the rows used as multiplicands. Other rows
can be omitted from the list without weakening the resulting lower bound. -/

namespace TernaryLWE
open MvPolynomial SemaevLastFall TernaryLWEProofSize
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype σ] [Fintype τ]

def form (a : σ → F) : MvPolynomial σ F := ∑ i, C (a i) * X i

def cube (t : MvPolynomial σ F) := t ^ 3 - t

def sample (a : σ → F) (b : F) := cube (form a - C b)

/-- The coordinate grid over the entire field. -/
def system (A : ι → σ → F) (b : ι → F) :=
  Set.range (fun i => sample (A i) (b i)) ∪
    Set.range (gridEquation (Finset.univ : Finset F) : σ → MvPolynomial σ F)

def ternary (F : Type) [Field F] [DecidableEq F] : Finset F := {0, 1, -1}

def augmented (A : ι → σ → F) (b : ι → F) :=
  Set.range (fun i => sample (A i) (b i)) ∪
    Set.range (gridEquation (ternary F) : σ → MvPolynomial σ F)

/-- A single matrix has the exclusion property simultaneously for all offsets. -/
def Hard (S : (ι → F) → Set (MvPolynomial σ F)) (D : ℕ) : Prop :=
  ∀ b p, p ∈ cappedSpace (S b) D → p.totalDegree ≤ 2 → p = 0

def project (e : τ ↪ σ) (A : ι → σ → F) : ι → τ → F := fun i j => A i (e j)

omit [Fintype F] [DecidableEq F] in
theorem form_degree (a : σ → F) : (form a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul (C (a i)) (X i : MvPolynomial σ F)).trans (by simp)

omit [Fintype F] [DecidableEq F] in
theorem sample_degree (a : σ → F) (b : F) : (sample a b).totalDegree ≤ 3 := by
  have hd := (totalDegree_sub (form a) (C b)).trans (max_le (form_degree a) (by simp : (C b : MvPolynomial σ F).totalDegree ≤ 1))
  exact (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ 3).trans
    (by omega)) (by omega))

omit [Fintype F] [DecidableEq F] [Fintype σ] [Fintype τ] in
theorem kill_X (e : τ ↪ σ) (j : τ) :
    killCompl e.injective (X (e j) : MvPolynomial σ F) = X j := by
  simpa only [rename_X] using killCompl_rename_app e.injective (X j : MvPolynomial τ F)

omit [Fintype F] [DecidableEq F] [Fintype σ] [Fintype τ] in
theorem kill_out (e : τ ↪ σ) (j : σ) (h : j ∉ Set.range e) :
    killCompl e.injective (X j : MvPolynomial σ F) = 0 := by
  simp [killCompl, h]

omit [Fintype F] [DecidableEq F] in
theorem kill_form (e : τ ↪ σ) (a : σ → F) :
    killCompl e.injective (form a) = form (a ∘ e) := by
  unfold form
  rw [map_sum]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro j hj
    rw [map_mul, kill_out e j hj, mul_zero]
  · intro i
    rw [map_mul, killCompl_C, kill_X]
    rfl

omit [Fintype F] [DecidableEq F] [Fintype σ] [Fintype τ] in
theorem kill_degree (e : τ ↪ σ) (p : MvPolynomial σ F) :
    (killCompl e.injective p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro a ha
  have h : a.mapDomain e ∈ p.support := by
    rwa [mem_support_iff, ← coeff_killCompl e.injective, ← mem_support_iff]
  simpa only [Finsupp.sum_mapDomain_index_inj e.injective] using le_totalDegree h

omit [Fintype F] [DecidableEq F] [Fintype σ] in
theorem support_card (p : MvPolynomial σ F) {a : σ →₀ ℕ} (h : a ∈ p.support) :
    a.support.card ≤ p.totalDegree := by
  apply le_trans _ (le_totalDegree h)
  change _ ≤ ∑ i ∈ a.support, a i
  calc
    _ = ∑ _i ∈ a.support, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

omit [Fintype F] in
theorem normal_small (hF : (ternary F).card = 3) (p : MvPolynomial τ F)
    (hp : p.totalDegree ≤ 2) : gridNormal (ternary F) p = p := by
  refine eq_of_degreeOf_lt_of_eval_eq (ternary F) _ _ ?_ ?_ (eval_gridNormal _ _)
  · intro i
    exact (degreeOf_gridInterpolant_le _ _ i).trans_lt (by rw [hF]; decide)
  · intro i
    exact (degreeOf_le_totalDegree p i).trans_lt (by omega)

theorem kill_seed (hF : (ternary F).card = 3) (e : τ ↪ σ) (A : ι → σ → F) (b : ι → F)
    (D : ℕ) (hD : 3 ≤ D) (p : MvPolynomial σ F) (hp : p ∈ system A b) :
    gridNormal (ternary F) (killCompl e.injective p) ∈ cappedSpace (augmented (project e A) b) D := by
  have hn : (ternary F).Nonempty := Finset.card_pos.mp (by omega)
  rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have eq : killCompl e.injective (sample (A i) (b i)) = sample (project e A i) (b i) := by
      simp only [sample, cube, map_sub, map_pow, killCompl_C, kill_form]
      rfl
    rw [eq]
    exact gridNormal_mem_of_mem _ hn (hF.le.trans hD)
      (fun j => Or.inr ⟨j,rfl⟩) (mem_cappedSpace_of_input (Or.inl ⟨i,rfl⟩)
        ((sample_degree _ _).trans hD))
  · have zero : gridNormal (ternary F) (killCompl e.injective
        (gridEquation (Finset.univ : Finset F) i)) = gridNormal (ternary F) (0 : MvPolynomial τ F) := by
      apply gridNormal_eq_of_eval_eq _ hn
      intro x _
      rw [gridEquation, map_prod, map_prod, map_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ (eval x (killCompl e.injective (X i : MvPolynomial σ F))))
        (by simp)
    rw [zero, normal_small hF _ (by simp)]
    exact Submodule.zero_mem _

/-- A list covering the multiplication predecessors of a derivation. Reuse
is free. Listing every displayed row also satisfies this condition. -/
def Proof (I : Set (MvPolynomial σ F)) (rows : List (MvPolynomial σ F))
    (p : MvPolynomial σ F) : Prop :=
  Derivable I (fun (_ : σ) u => u ∈ rows) (fun i => LinearMap.mulLeft F (X i)) p

variable [DecidableEq σ]

def large (s : ℕ) (rows : List (MvPolynomial σ F)) : Finset (Finset σ) :=
  (rows.toFinset.biUnion fun p => p.support.image Finsupp.support).filter fun t => s ≤ t.card

def size (rows : List (MvPolynomial σ F)) := (rows.map fun p => p.support.card).sum

omit [Fintype F] [Fintype σ] in
theorem large_le_size (s : ℕ) (rows : List (MvPolynomial σ F)) :
    (large s rows).card ≤ size rows := by
  unfold large
  apply (Finset.card_filter_le _ _).trans
  induction rows with
  | nil => simp [size]
  | cons p rows ih =>
    rw [List.toFinset_cons, Finset.biUnion_insert]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ih)

theorem replay (hF : (ternary F).card = 3) (e : τ ↪ σ) (A : ι → σ → F) (b : ι → F)
    (D s : ℕ) (hD : 3 ≤ D) (bound : 2 * s ≤ D + 1)
    (rows : List (MvPolynomial σ F)) (p : MvPolynomial σ F) (hp : Proof (system A b) rows p)
    (killed : ∀ t ∈ large s rows, ¬ ↑t ⊆ Set.range e) :
    gridNormal (ternary F) (killCompl e.injective p) ∈ cappedSpace (augmented (project e A) b) D := by
  have hn : (ternary F).Nonempty := Finset.card_pos.mp (by omega)
  refine restricted_normal_derivation (stepDegree := 1) (killCompl e.injective) _ hn
    (hF.le.trans hD) (fun j => Or.inr ⟨j,rfl⟩) ?_ (kill_seed hF e A b D hD) ?_
  · intro i
    apply (totalDegree_gridNormal_le_input _ hn _).trans
    exact (kill_degree _ _).trans (by simp)
  · induction hp with
    | seed h => exact .seed h
    | add _ _ il ir => exact .add il ir
    | smul a _ ih => exact .smul a ih
    | @mul i u hu _ ih =>
      apply Derivable.mul i _ ih
      have small (a) (ha : a ∈ (killCompl e.injective u).support) : a.support.card ≤ s-1 := by
        have h : a.mapDomain e ∈ u.support := by
          rwa [mem_support_iff, ← coeff_killCompl e.injective, ← mem_support_iff]
        by_contra! hbig
        apply killed (a.mapDomain e).support
        · exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
            ⟨u, List.mem_toFinset.mpr hu, Finset.mem_image_of_mem _ h⟩, by
              rw [Finsupp.mapDomain_support_of_injective e.injective, Finset.card_image_of_injective _ e.injective]
              omega⟩
        · rw [Finsupp.mapDomain_support_of_injective e.injective]
          exact fun j hj => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj; exact ⟨k, rfl⟩
      have h := totalDegree_normal_of_small_support _ hn _ (s-1) small
      rw [hF] at h
      omega

end
end TernaryLWE
