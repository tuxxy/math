import TernaryLWEDegree

/-! Block peeling in the graded proof. We work modulo an explicit lower
subspace. This permits cancellation across any number of large supports. -/
namespace TernaryLWE
open MvPolynomial
noncomputable section

section Peeling
variable {K V W β : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W] [DecidableEq β]

/-- Restrict to T and subtract the chosen section of the quotient.
The resulting projection fixes internal images, modulo lower degree,
and maps an S-image to an image supported on the intersection. -/
def Projects (f : V →ₗ[K] W) (low : Submodule K W)
    (U : Finset β → Submodule K V) (T : Finset β) : Prop :=
  ∃ P : W →ₗ[K] W, (∀ y ∈ low, P y ∈ low) ∧
    (∀ a ∈ U T, f a - P (f a) ∈ low) ∧
    ∀ S, ∀ b ∈ U S, P (f b) ∈ (U (S ∩ T)).map f ⊔ low

/-- Each peel replaces one maximal support by strictly smaller ones.
Ties are allowed and the choice of section may depend on T. -/
theorem peel_blocks (f : V →ₗ[K] W) (low : Submodule K W)
    (B : Submodule K V) (U : Finset β → Submodule K V)
    (mono : Monotone U) (family : Finset (Finset β))
    (down : ∀ T ∈ family, ∀ S, S ⊆ T → S ∈ family)
    (internal : ∀ T ∈ family, ∀ a ∈ U T, f a ∈ low → a ∈ B)
    (split : ∀ T ∈ family, Projects f low U T)
    (x : V) (hx : x ∈ family.sup U) (cycle : f x ∈ low) :
    x ∈ B := by
  induction family using Finset.strongInductionOn generalizing x with
  | _ family ih =>
    by_cases empty : family = ∅
    · have h : x = 0 := by simpa [empty] using hx
      rw [h]; exact B.zero_mem
    obtain ⟨T,hT,maximal⟩ := Finset.exists_max_image family Finset.card
      (Finset.ne_empty_iff_nonempty.mp empty)
    let rest := family.erase T
    have stays (S) (hs : S ∈ rest) : S ∩ T ∈ rest := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hs
      refine Finset.mem_erase.mpr ⟨?_,down T hT _ Finset.inter_subset_right⟩
      intro eq
      have sub : T ⊆ S := eq ▸ Finset.inter_subset_left
      exact ne (Finset.eq_of_subset_of_card_le sub (maximal S mem)).symm
    have hr : rest ⊂ family := Finset.erase_ssubset hT
    have rest_down : ∀ S ∈ rest, ∀ R, R ⊆ S → R ∈ rest := by
      intro S hs R sub
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hs
      refine Finset.mem_erase.mpr ⟨?_,down S mem R sub⟩
      rintro rfl
      exact ne (Finset.eq_of_subset_of_card_le sub (maximal S mem)).symm
    have dec : family.sup U = U T ⊔ rest.sup U := by
      rw [← Finset.sup_insert, Finset.insert_erase hT]
    rw [dec] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨P,pl,fix,cross⟩ := split T hT
    let smaller := U T ⊓ rest.sup U
    have inc : rest.sup U ≤ (smaller.map f ⊔ low).comap (P.comp f) := by
      apply Finset.sup_le
      intro S hs u hu
      have hm : U (S ∩ T) ≤ smaller := le_inf (mono Finset.inter_subset_right)
        (Finset.le_sup (f := U) (stays S hs))
      exact (show (U (S ∩ T)).map f ⊔ low ≤ smaller.map f ⊔ low from
        sup_le_sup (Submodule.map_mono hm) le_rfl) (cross S u hu)
    have small : P (f b) ∈ smaller.map f ⊔ low := inc hb
    have hit : f a ∈ smaller.map f ⊔ low := by
      rw [map_add] at cycle
      have H := Submodule.sub_mem (smaller.map f ⊔ low)
        (Submodule.mem_sup_right (pl _ cycle)) small
      rw [map_add, add_sub_cancel_right] at H
      simpa only [sub_add_cancel] using Submodule.add_mem (smaller.map f ⊔ low)
        (Submodule.mem_sup_right (fix a ha)) H
    obtain ⟨_,⟨c,hc,rfl⟩,z,hz,hrep⟩ := Submodule.mem_sup.mp hit
    have diff : f (a-c) ∈ low := by rw [map_sub, ← hrep, add_sub_cancel_left]; exact hz
    have solved := internal T hT (a-c) ((U T).sub_mem ha hc.1) diff
    have reduced : f (c+b) ∈ low := by
      have h := low.sub_mem cycle diff
      rwa [← map_sub, show a+b-(a-c) = c+b by abel] at h
    have hb' := ih rest hr rest_down (fun S hs => internal S (hr.1 hs))
      (fun S hs => split S (hr.1 hs)) (c+b) ((rest.sup U).add_mem hc.2 hb) reduced
    convert B.add_mem solved hb' using 1
    abel
end Peeling


section Assignment
variable {F σ ι β : Type} [Field F] [Fintype σ] [Fintype ι] [DecidableEq ι]
  [DecidableEq β] [Fintype β]

/-- Every variable belongs to one block. The form for row i uses the
blocks in edge i. A monomial is charged to their union. -/
def assigned (block : σ → β) (edge : ι → Finset β) (i : ι) (m : σ →₀ ℕ) :=
  edge i ∪ m.support.image block

def blockSpace (F : Type) [Field F] (block : σ → β) (edge : ι → Finset β)
    (k : ℕ) (T : Finset β) : Submodule F (ι → Fn σ F) :=
  Submodule.span F { a | ∃ (i : ι) (m : σ →₀ ℕ) (c : F),
    m.sum (fun _ n => n) ≤ k ∧ assigned block edge i m ⊆ T ∧
    a = Pi.single i (values (monomial m c)) }

def blocks (β : Type) [Fintype β] (d : ℕ) :=
  (Finset.univ : Finset (Finset β)).filter fun T => T.card ≤ d

omit [Fintype σ] [Fintype ι] [Fintype β] in
theorem blocks_mono (block : σ → β) (edge : ι → Finset β) (k : ℕ) :
    Monotone (blockSpace F block edge k) := by
  intro T S h
  apply Submodule.span_mono
  rintro a ⟨i,m,c,hk,sub,rfl⟩
  exact ⟨i,m,c,hk,sub.trans h,rfl⟩

omit [Fintype σ] in
theorem support_cover (block : σ → β) (edge : ι → Finset β) (arity : ∀ i, (edge i).card ≤ 3)
    (k : ℕ) (a : ι → Fn σ F) (ha : ∀ i, a i ∈ below (k+1)) :
    a ∈ (blocks β (k+3)).sup (blockSpace F block edge k) := by
  classical
  let V := (blocks β (k+3)).sup (blockSpace F block edge k)
  have terms (i : ι) : Pi.single i (a i) ∈ V := by
    rcases mem_below.mp (ha i) with zero | ⟨p,hp,e⟩
    · simp [zero]
    rw [← e]
    have eq : (Pi.single i (values p) : ι → Fn σ F) = ∑ m ∈ p.support,
        (Pi.single i (values (monomial m (p.coeff m))) : ι → Fn σ F) := by
      ext j x
      by_cases ji : j = i
      · subst j
        simp only [Finset.sum_apply, Pi.single_eq_same]
        simp only [← Finset.sum_apply, ← map_sum, support_sum_monomial_coeff]
      · simp [Finset.sum_apply,ji]
    rw [eq]
    apply Submodule.sum_mem
    intro m hm
    have occ : assigned block edge i m ∈ blocks β (k+3) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(Finset.card_union_le _ _).trans ?_⟩
      have hh := Finset.card_image_le (s := m.support) (f := block)
      have := support_card p hm
      have := arity i
      omega
    apply Finset.le_sup (f := blockSpace F block edge k) occ
    exact Submodule.subset_span ⟨i,m,_,(le_totalDegree hm).trans (by omega),Finset.Subset.rfl,rfl⟩
  have eq : a = ∑ i, Pi.single i (a i) := by
    ext j x
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  rw [eq]
  exact V.sum_mem fun i _ => terms i

/-- Only internal complexes and the support-preserving projections for
sets of at most k+3 blocks are needed to bound a global degree k+3. -/
theorem exact_at_of_blocks (A : ι → σ → F) (t k : ℕ)
    (block : σ → β) (edge : ι → Finset β) (arity : ∀ i, (edge i).card ≤ 3)
    (internal : ∀ T : Finset β, T.card ≤ k+3 →
      ∀ a ∈ blockSpace F block edge k T, act (lead ∘ A) a ∈ below (k+3) →
        a ∈ Submodule.span F {u | Boundary A t k u})
    (sections : ∀ T : Finset β, T.card ≤ k+3 →
      Projects (act (lead ∘ A)) (below (k+3)) (blockSpace F block edge k) T) :
    ExactAt A t k := by
  intro a ha hc
  apply peel_blocks (act (lead ∘ A)) (below (k+3)) _ _ (blocks_mono block edge k)
    (blocks β (k+3)) _ _ _ a (support_cover block edge arity k a ha) hc
  · intro T ht S sub
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.card_le_card sub).trans
      (Finset.mem_filter.mp ht).2⟩
  · exact fun T ht => internal T (Finset.mem_filter.mp ht).2
  · exact fun T ht => sections T (Finset.mem_filter.mp ht).2

end Assignment
end
end TernaryLWE
