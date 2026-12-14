import TernaryLWESweep

/-! Block projections by finite differences. The construction avoids
tensor products. It applies to prime-field base grids, with three private
directions per row inside each small set of blocks. -/
namespace TernaryLWE
noncomputable section

variable {F σ ι β : Type} [Field F] [Fintype F] [CharP F (Fintype.card F)]
    [Fintype σ] [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {block : σ → β} {edge : ι → Finset β} {A : ι → σ → F}

def Directions (A : ι → σ → F) (block : σ → β) (edge : ι → Finset β) (E : Finset ι) :=
  ∀ i ∈ E, ∃ w : Fin 3 → σ → F, Covers block (edge i) w ∧
    (∀ l, axis (A i) (w l) = 1) ∧ ∀ j ∈ E, j ≠ i → ∀ l, axis (A j) (w l) = 0

theorem residual (based : ∀ i, Based block (edge i) (A i)) (hq : 3 ≤ Fintype.card F)
    (k : ℕ) (E : Finset ι) (dirs : Directions A block edge E) :
    ∃ R : Fn σ F →ₗ[F] Fn σ F, (∀ x ∈ below (k+3), R x ∈ below (k+3)) ∧
      (∀ i ∈ E, ∀ h ∈ below (k+1), R (h * lead (A i)) ∈ below (k+3)) ∧
      ∀ S, ∀ p ∈ localFns F block S ⊓ below (k+4),
        p - R p ∈ (blockSpace F block edge k S).map (act (lead ∘ A)) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨LinearMap.id,fun _ h => h,by simp,by simp⟩
  | @insert i E hi ih =>
    obtain ⟨w,cover,dual,off⟩ := dirs i (Finset.mem_insert_self ..)
    have rest : Directions A block edge E := by
      intro j hj
      obtain ⟨u,hu,fd,others⟩ := dirs j (Finset.mem_insert_of_mem hj)
      exact ⟨u,hu,fd,fun l hl => others l (Finset.mem_insert_of_mem hl)⟩
    obtain ⟨R,low,kill,changeR⟩ := ih rest
    let d := Fintype.card F - 3
    refine ⟨R.comp (sweep (A i) w d),fun x hx => low _ (sweep_low hx _ _ _),?_,?_⟩
    · intro j hj h dh
      rw [LinearMap.comp_apply]
      rcases Finset.mem_insert.mp hj with rfl | mem
      · exact low _ (sweep_lead dual dh hq)
      · have ne : j ≠ i := by rintro rfl; contradiction
        rw [sweep_mul (off j (Finset.mem_insert_of_mem mem) ne)]
        exact kill j mem _ (sweep_low dh _ _ _)
    · intro S p hp
      obtain ⟨step,hnext⟩ := sweep_change based i cover d hp
      simpa only [LinearMap.comp_apply,sub_add_sub_cancel] using
        Submodule.add_mem _ step (changeR S _ hnext)

theorem projection (based : ∀ i, Based block (edge i) (A i)) (hq : 3 ≤ Fintype.card F)
    (k : ℕ) (T : Finset β) (dirs : Directions A block edge (inside edge T)) :
    Projects (act (lead ∘ A)) (below (k+3)) (blockSpace F block edge k) T := by
  obtain ⟨R,low,kill,changeR⟩ := residual based hq k _ dirs
  refine ⟨(LinearMap.id - R).comp (clip block T),?_,?_,?_⟩
  · intro y hy
    have hc := clip_below hy block T
    exact Submodule.sub_mem _ hc (low _ hc)
  · intro a ha
    have localA := (local_image based ha).1
    rw [LinearMap.comp_apply,clip_fix localA,LinearMap.sub_apply,LinearMap.id_apply,
      sub_sub_cancel]
    have inc : blockSpace F block edge k T ≤ (below (k+3)).comap (R.comp (act (lead ∘ A))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,m,c,dm,sub,rfl⟩
      change R (act (lead ∘ A) (Pi.single i (values (MvPolynomial.monomial m c)))) ∈ below (k+3)
      rw [act_single]
      apply kill
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left.trans sub⟩
      · exact below_values ((MvPolynomial.totalDegree_monomial_le _ _).trans_lt
          (Nat.lt_succ_of_le dm))
    exact inc ha
  · intro S b hb
    have im := local_image based hb
    exact Submodule.mem_sup_left (changeR (S ∩ T) (clip block T _)
      ⟨clip_inter im.1 T,clip_below im.2 block T⟩)

variable [Fintype β] [DecidableEq F]

/-- Deterministic specialization on the prime base grid, including all
grades across the first occurrence of field equations. -/
theorem block_exactness (D t : ℕ) (hq : Fintype.card F = 2*t+3)
    (arity : ∀ i, (edge i).card ≤ 3) (based : ∀ i, Based block (edge i) (A i))
    (dirs : ∀ T : Finset β, T.card ≤ D → Directions A block edge (inside edge T)) :
    ExactThrough A t D := by
  apply exact_of_sections A hq D block edge arity
  · intro T ht i hi
    obtain ⟨w,_,dual,off⟩ := dirs T ht i hi
    exact ⟨w 0,dual 0,fun j hj ne => off j hj ne 0⟩
  · intro k hk T ht
    exact projection based (by omega) k T (dirs T (ht.trans hk))

end
end TernaryLWE
