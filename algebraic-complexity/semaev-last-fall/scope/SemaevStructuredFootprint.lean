import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Root counting for structured Semaev grids

Finite root, footprint, and incidence counts for the deterministic readout.
The multivariate interpolation and Laurent specialization use the split grid
algebra as in the written proof.
-/

namespace SemaevStructuredFootprint

open Finset Polynomial

variable {F I J : Type*} [Field F] [DecidableEq F]

/-- Every finite set of roots of a nonzero polynomial is bounded by its degree. -/
theorem grid_roots_card_le (nodes : Finset F) (p : F[X]) (hp : p ≠ 0) :
    (nodes.filter fun x => p.eval x = 0).card ≤ p.natDegree := by
  apply card_le_degree_of_subset_roots
  intro x hx
  rw [mem_roots hp, IsRoot.def]
  exact (mem_filter.mp (show x ∈ nodes.filter (fun y => p.eval y = 0) from hx)).2

/-- The univariate step of the lexicographic footprint bound. Whenever
the leading coefficient survives, a fibre of degree at most e has at least
N-e nonzero evaluations. -/
theorem footprint_fibre_step (nodes : Finset F) (fibres nonzeroLead : Finset I)
    (p : I → F[X]) (e : ℕ) (hlead : nonzeroLead ⊆ fibres)
    (hp : ∀ i ∈ nonzeroLead, p i ≠ 0 ∧ (p i).natDegree ≤ e) :
    nonzeroLead.card * (nodes.card - e) ≤
      ∑ i ∈ fibres, (nodes.filter fun x => (p i).eval x ≠ 0).card := by
  calc
    nonzeroLead.card * (nodes.card - e) = ∑ _i ∈ nonzeroLead, (nodes.card - e) :=
      (sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ i ∈ nonzeroLead, (nodes.filter fun x => (p i).eval x ≠ 0).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hne, hdegree⟩ := hp i hi
      have hroots := (grid_roots_card_le nodes (p i) hne).trans hdegree
      have hsplit := card_filter_add_card_filter_not (s := nodes) (fun x => (p i).eval x = 0)
      apply Nat.sub_le_iff_le_add.mpr
      simpa only [Nat.add_comm] using hsplit.symm.trans_le (Nat.add_le_add_right hroots _)
    _ ≤ ∑ i ∈ fibres, (nodes.filter fun x => (p i).eval x ≠ 0).card :=
      sum_le_sum_of_subset hlead

/-- A masked leading monomial has at least m-K low exponents. -/
theorem masked_exponent_product (axes : Finset J) (e : J → ℕ) (N H K : ℕ)
    (hH : H ≤ N) (hnormal : ∀ i ∈ axes, e i < N)
    (hmask : (axes.filter fun i => H ≤ e i).card ≤ K) :
    (N - H + 1) ^ (axes.card - K) ≤ ∏ i ∈ axes, (N - e i) := by
  let low := axes.filter fun i => ¬ H ≤ e i
  have hcount : axes.card - K ≤ low.card := by
    have hsplit := card_filter_add_card_filter_not (s := axes) (fun i => H ≤ e i)
    change (axes.filter fun i => H ≤ e i).card + low.card = axes.card at hsplit
    omega
  calc
    (N - H + 1) ^ (axes.card - K) ≤ (N - H + 1) ^ low.card :=
      Nat.pow_le_pow_right (by omega) hcount
    _ = ∏ _i ∈ low, (N - H + 1) := by simp
    _ ≤ ∏ i ∈ low, (N - e i) := by
      apply Finset.prod_le_prod
      intro i hi
      have hlow := (mem_filter.mp hi).2
      omega
    _ ≤ ∏ i ∈ axes, (N - e i) :=
      prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun i hi _ => by
        have := hnormal i hi
        omega

/-- A large number of represented targets forces a nonempty sparse fibre. -/
theorem exists_sparse_root_fibre (grid : Finset I) (targets : Finset F)
    (p : I → F[X]) (d distance : ℕ)
    (hpoly : ∀ i ∈ grid, p i ≠ 0 ∧ (p i).natDegree ≤ d)
    (hhit : ∀ t ∈ targets, ∃ i ∈ grid, (p i).eval t = 0)
    (hyield : grid.card * d < targets.card * distance) :
    ∃ t ∈ targets, (grid.filter fun i => (p i).eval t = 0).Nonempty ∧
      (grid.filter fun i => (p i).eval t = 0).card < distance := by
  have hcount :
      (∑ t ∈ targets, (grid.filter fun i => (p i).eval t = 0).card) =
        ∑ i ∈ grid, (targets.filter fun t => (p i).eval t = 0).card := by
    simp only [card_filter]
    rw [sum_comm]
  have hupper :
      (∑ t ∈ targets, (grid.filter fun i => (p i).eval t = 0).card) ≤ grid.card * d := by
    rw [hcount]
    calc
      _ ≤ ∑ _i ∈ grid, d := sum_le_sum fun i hi =>
        (grid_roots_card_le targets (p i) (hpoly i hi).1).trans (hpoly i hi).2
      _ = grid.card * d := sum_const_nat fun _ _ => rfl
  by_contra! hnone
  have hlower : targets.card * distance ≤
      ∑ t ∈ targets, (grid.filter fun i => (p i).eval t = 0).card := by
    calc
      _ = ∑ _t ∈ targets, distance := (sum_const_nat fun _ _ => rfl).symm
      _ ≤ _ := sum_le_sum fun t ht => by
        obtain ⟨i, hi, hroot⟩ := hhit t ht
        exact hnone t ht ⟨i, mem_filter.mpr ⟨hi, hroot⟩⟩
  omega

omit [DecidableEq F] in
/-- Clearing a maximal pole leaves exactly the cells of maximal order. -/
theorem residue_cell_ne_zero_iff (units : I → F) (order : I → ℕ) (v : ℕ)
    (hunit : ∀ i, units i ≠ 0) (hmax : ∀ i, order i ≤ v) (i : I) :
    (0 : F) ^ (v - order i) / units i ≠ 0 ↔ order i = v := by
  have hiff : v - order i = 0 ↔ order i = v := by
    have := hmax i
    omega
  rw [← hiff, div_ne_zero_iff]
  by_cases h : v - order i = 0 <;> simp [h, hunit i]

open scoped Pointwise

/-- Split a long sum into full blocks and one remainder. A translate of the
remainder sumset embeds in a full block, even when the grid is structured. -/
theorem sumset_blocks_card {G : Type*} [AddGroup G] [DecidableEq G]
    (A : Finset G) (hne : A.Nonempty) (blocks width remainder : ℕ)
    (hrem : remainder ≤ width) :
    ((blocks * width + remainder) • A).card ≤ (width • A).card ^ (blocks + 1) := by
  have hr : (remainder • A).card ≤ (width • A).card := by
    have hnonempty : ((width - remainder) • A).Nonempty := hne.nsmul
    have h := card_le_card_add_left (t := remainder • A) hnonempty
    rwa [← add_nsmul, Nat.sub_add_cancel hrem] at h
  rw [add_nsmul, Nat.mul_comm blocks width, mul_nsmul, pow_succ]
  exact card_add_le.trans
    (Nat.mul_le_mul (card_nsmul_le (s := width • A) (n := blocks)) hr)

/-- If each starting sum can choose a buffer from a fixed pool, the number
of resulting sums is at least the number of starts divided by the pool size. -/
theorem buffer_image_card {G : Type*} [AddGroup G] [DecidableEq G]
    (starts pool : Finset G) (buffer : G → G)
    (hbuffer : ∀ s ∈ starts, buffer s ∈ pool) :
    starts.card ≤ (starts.image fun s => s + buffer s).card * pool.card := by
  let ends := starts.image fun s => s + buffer s
  have hmap : (starts : Set G).MapsTo
      (fun s => (s + buffer s, buffer s)) (ends.product pool : Set (G × G)) := by
    intro s hs
    change (s + buffer s, buffer s) ∈ ends.product pool
    exact mem_product.mpr ⟨mem_image_of_mem (fun t => t + buffer t) hs, hbuffer s hs⟩
  have hinj : (starts : Set G).InjOn (fun s => (s + buffer s, buffer s)) := by
    intro s _ t _ h
    have hsum := congrArg Prod.fst h
    have hbuf := congrArg Prod.snd h
    change buffer s = buffer t at hbuf
    change s + buffer s = t + buffer t at hsum
    rw [hbuf] at hsum
    exact add_right_cancel hsum
  simpa only [product_eq_sprod, card_product, ends] using card_le_card_of_injOn _ hmap hinj

end SemaevStructuredFootprint
