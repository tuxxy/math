import TernaryLWEDivision

/-! Local exactness by eliminating a row along its private direction.
All calculations are in functions on the full base-field grid, with
lower degree discarded only after controlling the filtered products. -/
namespace TernaryLWE
open MvPolynomial
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype σ]
  [DecidableEq ι] {t k : ℕ}

omit [Fintype F] [DecidableEq F] in
theorem lead_fixed {a v b : σ → F} (h : axis b v = 0) : FixedOn a v (lead b) := by
  intro x c
  simp [lead_eq, axis_line, h]

omit [Fintype F] [DecidableEq F] in
theorem single_boundary (A : ι → σ → F) (i : ι) {x : Fn σ F}
    (hx : x ∈ singleRem (A i) t k) :
    Pi.single i x ∈ Submodule.span F {u | Boundary A t k u} := by
  obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  rw [Pi.single_add]
  apply Submodule.add_mem
  · apply Submodule.subset_span
    apply Boundary.lower
    intro j
    by_cases h : j = i
    · simpa [h]
    · simp [h]
  · have hh := Boundary.field (A := A) (t := t) (k := k) i z hz
    rw [map_pow] at hh
    exact Submodule.subset_span hh

omit [DecidableEq F] in
theorem rem_product {a : σ → F} (hq : Fintype.card F = 2*t+3)
    {x : Fn σ F} (hx : x ∈ singleRem a t k) :
    x * lead a ∈ below (k+3) := by
  obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  change (y + z * axis a ^ (2*t)) * lead a ∈ below _
  rw [add_mul, mul_assoc, axis_wrap a hq]
  apply Submodule.add_mem
  · rw [lead_eq]
    exact below_mul hy (axis_pow _ _) (by omega)
  · have ha : axis a ∈ below 2 := by simpa using axis_pow a 1
    exact below_mul hz ha (by omega)

omit [Fintype F] [DecidableEq F] in
theorem cube_product {x : Fn σ F} (a : σ → F) (hx : x ∈ below (k+1-3)) :
    x * lead a ∈ below (k+1) := by
  by_cases small : k+1 ≤ 3
  · have : x = 0 := by simpa [below, Nat.sub_eq_zero_of_le small] using hx
    simp [this]
  rw [lead_eq]
  exact below_mul hx (axis_pow _ _) (by omega)

def Private (A : ι → σ → F) (E : Finset ι) :=
  ∀ i ∈ E, ∃ v, axis (A i) v = 1 ∧ ∀ j ∈ E, j ≠ i → axis (A j) v = 0

set_option maxHeartbeats 650000 in
/-- Eliminate one row by division. The remainder is a field boundary
modulo lower-degree terms. Quotients in the other slots give pair
boundaries with the eliminated row. -/
theorem internal (A : ι → σ → F) (hq : Fintype.card F = 2*t+3)
    (E : Finset ι) (dirs : Private A E)
    (a : ι → Fn σ F) (deg : ∀ i ∈ E, a i ∈ below (k+1))
    (cycle : ∑ i ∈ E, a i * lead (A i) ∈ below (k+3)) :
    ∑ i ∈ E, (Pi.single i (a i) : ι → Fn σ F) ∈
      Submodule.span F {u | Boundary A t k u} := by
  induction E using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i E hi ih =>
    rw [Finset.sum_insert hi] at cycle ⊢
    obtain ⟨v,dual,off⟩ := dirs i (Finset.mem_insert_self ..)
    have rest : Private A E := by
      intro j hj
      obtain ⟨u,hu,rest⟩ := dirs j (Finset.mem_insert_of_mem hj)
      exact ⟨u,hu,fun l hl => rest l (Finset.mem_insert_of_mem hl)⟩
    let δ := divide (A i) v
    let q := fun j => δ (a j)
    let b := fun j => a j - q j * lead (A i)
    let w := a i + ∑ j ∈ E, q j * lead (A j)
    have dq (j) (hj : j ∈ E) : q j ∈ below (k+1-3) :=
      divide_below dual (deg j (Finset.mem_insert_of_mem hj))
    have db (j) (hj : j ∈ E) : b j ∈ below (k+1) :=
      Submodule.sub_mem _ (deg j (Finset.mem_insert_of_mem hj)) (cube_product _ (dq j hj))
    have rwδ : δ (∑ j ∈ E, a j * lead (A j)) = ∑ j ∈ E, q j * lead (A j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact divide_fixed _ _ (lead_fixed (off j (Finset.mem_insert_of_mem hj)
        (by rintro rfl; contradiction)))
    have hw : w ∈ singleRem (A i) t k := by
      have total : δ (a i * lead (A i) + ∑ j ∈ E, a j * lead (A j)) ∈ below k := by
        simpa using divide_below dual cycle
      rw [map_add, rwδ] at total
      have di := divide_remainder dual hq (deg i (Finset.mem_insert_self ..))
      change a i - δ _ ∈ _ at di
      have H := Submodule.add_mem (singleRem (A i) t k) di (Submodule.mem_sup_left total)
      rwa [← add_assoc, sub_add_cancel] at H
    have hc : ∑ j ∈ E, b j * lead (A j) ∈ below (k+3) := by
      have eq : ∑ j ∈ E, b j * lead (A j) =
          (a i * lead (A i) + ∑ j ∈ E, a j * lead (A j)) - w * lead (A i) := by
        simp only [w,b,sub_mul,Finset.sum_sub_distrib,add_mul,Finset.sum_mul,
          add_sub_add_left_eq_sub]
        refine congrArg (fun z : Fn σ F => (∑ j ∈ E, a j * lead (A j)) - z) ?_
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [eq]
      exact Submodule.sub_mem _ cycle (rem_product hq hw)
    have sub := ih rest b db hc
    let B := Submodule.span F {u | Boundary A t k u}
    have hp : (∑ j ∈ E, (Pi.single j (q j * lead (A i)) -
        Pi.single i (q j * lead (A j)) : ι → Fn σ F)) ∈ B := by
      apply Submodule.sum_mem
      intro j hj
      exact Submodule.subset_span (Boundary.pair _ _ _ (dq j hj))
    have eq : Pi.single i (∑ j ∈ E, q j * lead (A j)) =
        ∑ j ∈ E, (Pi.single i (q j * lead (A j)) : ι → Fn σ F) := by
      funext l
      by_cases h : l = i <;> simp [Finset.sum_apply,h]
    have H := B.add_mem (B.add_mem (single_boundary A i hw) sub) hp
    simp only [w,b,Pi.single_add,Pi.single_sub,Finset.sum_sub_distrib,eq] at H
    change _ ∈ B
    rw [show ∀ x y u v : ι → Fn σ F, x + y + (u - v) + (v - y) = x + u by intros; abel] at H
    exact H


variable [Fintype ι]

theorem exact_of_private (A : ι → σ → F) (hq : Fintype.card F = 2*t+3)
    (dirs : Private A Finset.univ) (D : ℕ) : ExactThrough A t D := by
  intro k _ a ha hc
  have H := internal A hq Finset.univ dirs a (fun i _ => ha i) hc
  have eq : ∑ i, (Pi.single i (a i) : ι → Fn σ F) = a := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rwa [eq] at H

variable {β : Type} [DecidableEq β] [Fintype β]

def inside (edge : ι → Finset β) (T : Finset β) :=
  Finset.univ.filter fun i => edge i ⊆ T

omit [Fintype F] [DecidableEq F] [Fintype σ] [Fintype β] in
theorem block_degrees (block : σ → β) (edge : ι → Finset β) (T : Finset β)
    {a : ι → Fn σ F} (ha : a ∈ blockSpace F block edge k T) :
    (∀ i, a i ∈ below (k+1)) ∧ ∀ i, i ∉ inside edge T → a i = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i,m,c,dm,sub,rfl⟩
    constructor
    · intro j
      by_cases ji : j = i
      · subst j
        rw [Pi.single_eq_same]
        exact below_values ((totalDegree_monomial_le _ _).trans_lt (Nat.lt_succ_of_le dm))
      · simp [ji]
    · intro j hj
      have ne : j ≠ i := by
        rintro rfl
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.subset_union_left.trans sub⟩)
      simp [ne]
  · simp
  · rintro x y _ _ ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun i => Submodule.add_mem _ (hx i) (hy i),fun i hi => by simp [hx' i hi,hy' i hi]⟩
  · rintro c x _ ⟨hx,hx'⟩
    exact ⟨fun i => Submodule.smul_mem _ c (hx i),fun i hi => by simp [hx' i hi]⟩

/-- Only the private directions for internal rows and the projection
property remain as inputs to the deterministic block argument. -/
theorem exact_of_sections (A : ι → σ → F) (hq : Fintype.card F = 2*t+3)
    (D : ℕ) (block : σ → β) (edge : ι → Finset β) (arity : ∀ i, (edge i).card ≤ 3)
    (dirs : ∀ T : Finset β, T.card ≤ D → Private A (inside edge T))
    (sections : ∀ k, k+3 ≤ D → ∀ T : Finset β, T.card ≤ k+3 →
      Projects (act (lead ∘ A)) (below (k+3)) (blockSpace F block edge k) T) :
    ExactThrough A t D := by
  intro k hk
  apply exact_at_of_blocks A t k block edge arity _ (sections k hk)
  intro T ht a ha hc
  obtain ⟨deg,out⟩ := block_degrees block edge T ha
  have eq : ∑ i ∈ inside edge T, (Pi.single i (a i) : ι → Fn σ F) = a := by
    funext j
    by_cases hj : j ∈ inside edge T
    · simp [Finset.sum_apply,Pi.single_apply,hj]
    · simp [Finset.sum_apply,Pi.single_apply,hj,out j hj]
  have small : ∑ i ∈ inside edge T, a i * lead (A i) ∈ below (k+3) := by
    rw [← eq, map_sum] at hc
    simpa only [act_single,Function.comp_apply] using hc
  have h := internal A hq _ (dirs T (ht.trans hk)) a (fun i _ => deg i) small
  rwa [eq] at h

end
end TernaryLWE
