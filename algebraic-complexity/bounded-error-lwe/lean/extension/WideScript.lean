import WideReplay

/-! All displayed lines can be replayed after restriction to the
small ternary system, including the input lines themselves. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype σ] [Fintype τ]


variable [Fintype F] [DecidableEq F] [CharP F (Fintype.card F)]
    [DecidableEq σ] [DecidableEq τ]
    {D s : ℕ} {A : ι → σ → F} {b : ι → F} {E : ι → Finset F} {S : σ → Finset F}
    {rows : List (MvPolynomial σ F)} {p : MvPolynomial σ F}

theorem script_replay (hF : (ternary F).card = 3) (e : τ ↪ σ)
    (hd : 3 ≤ D) (pos : 0 < s) (bound : 2*s ≤ D+1)
    (he : ∀ i, ternary F ⊆ E i) (hs : ∀ j, ternary F ⊆ S j)
    (valid : Script (system A b E S) rows) (mem : p ∈ rows)
    (killed : ∀ t ∈ large s rows, ¬ ↑t ⊆ Set.range e) :
    gridNormal (ternary F) (killCompl e.injective p) ∈
      cappedSpace (augmented (project e A) b) D := by
  have ng := grid_nonempty F
  have small (u) (hu : u ∈ rows) (a) (ha : a ∈ (killCompl e.injective u).support) :
      a.support.card < s := by
    have h : a.mapDomain e ∈ u.support := by
      rwa [mem_support_iff, ← coeff_killCompl e.injective, ← mem_support_iff]
    by_contra! hbig
    apply killed (a.mapDomain e).support
    · exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨u, List.mem_toFinset.mpr hu, Finset.mem_image_of_mem _ h⟩, by
          rw [Finsupp.mapDomain_support_of_injective e.injective, Finset.card_image_of_injective _ e.injective]
          exact hbig⟩
    rw [Finsupp.mapDomain_support_of_injective e.injective]
    exact fun j hj => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj; exact ⟨k, rfl⟩
  let src : Set (MvPolynomial σ F) := {u | u ∈ system A b E S ∧ u ∈ rows}
  have pay (u) (hu : u ∈ src) :
      gridNormal (ternary F) (killCompl e.injective u) ∈
        cappedSpace (augmented (project e A) b) D := by
    have sm := small u hu.2
    rcases hu.1 with (⟨i,rfl⟩|⟨j,rfl⟩)|⟨j,rfl⟩
    · rw [project_input] at sm ⊢
      exact replay_input (A:=project e A) (b:=b) hF hd pos bound i _ (he i) sm
    · rw [projected_grid hF e _ _ (hs j)]
      exact Submodule.zero_mem _
    rw [projected_grid hF e _ _ (Finset.subset_univ _)]
    exact Submodule.zero_mem _
  apply restricted_normal_derivation (stepDegree:=1) (killCompl e.injective) _ ng
    (by omega) (fun j => Or.inr ⟨j,rfl⟩) _ pay
  · have aux : ∀ (ys : List (MvPolynomial σ F)), Script (system A b E S) ys →
        ys ⊆ rows → ∀ v ∈ ys, Proof src rows v := by
      intro ys proof
      induction proof with
      | start => simp
      | input _ seed ih =>
        intro sub v h
        rcases List.mem_cons.mp h with rfl|old
        · exact .seed ⟨seed,sub (List.mem_cons.mpr (Or.inl rfl))⟩
        exact ih (fun _ h => sub (List.mem_cons_of_mem _ h)) _ old
      | combine _ hl hr a c ih =>
        intro sub v h
        have prev := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
        rcases List.mem_cons.mp h with rfl|old
        · exact .add (.smul a (prev _ hl)) (.smul c (prev _ hr))
        exact prev _ old
      | multiply _ hq j ih =>
        intro sub v h
        have prev := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
        rcases List.mem_cons.mp h with rfl|old
        · exact Derivable.mul j (sub (List.mem_cons_of_mem _ hq)) (prev _ hq)
        exact prev _ old
    have covered := aux rows valid (List.Subset.refl _) p mem
    clear mem
    induction covered with
    | seed h => exact .seed h
    | add _ _ il ir => exact .add il ir
    | smul a _ ih => exact .smul a ih
    | @mul i u hu _ ih =>
      apply Derivable.mul i _ ih
      have h := totalDegree_normal_of_small_support _ ng (killCompl e.injective u)
        (s-1) (fun a ha => Nat.le_sub_one_of_lt (small u hu a ha))
      rw [hF] at h
      omega
  · intro j
    apply (totalDegree_gridNormal_le_input _ ng _).trans
    exact (kill_degree _ _).trans (by simp)

end
end TernaryLWE.Extension.Wide
