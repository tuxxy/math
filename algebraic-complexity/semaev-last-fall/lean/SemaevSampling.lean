module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Embedding
import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Sampling estimates for Semaev systems on random shared grids

An ordered sample consists of an independent target and an injective list
of labels. The target may coincide with a grid label.
-/

@[expose] public section

namespace SemaevLastFall

open scoped BigOperators
open Function

/-- The finite space for a uniformly ordered grid and independent target. -/
abbrev OrderedSample (F : Type*) (n : ℕ) := F × (Fin n ↪ F)

/-- List the grid labels first and the independent target last. -/
def sampleValues {F : Type*} {n : ℕ} (x : OrderedSample F n) : Fin (n + 1) → F :=
  Fin.snoc x.2 x.1

theorem card_orderedSample (F : Type*) [Fintype F] {n : ℕ} :
    Fintype.card (OrderedSample F n) = Fintype.card F * (Fintype.card F).descFactorial n := by
  classical
  simp

private def extendSampleEquiv (F : Type*) (n : ℕ) :
    (Σ x : OrderedSample F n, {a : F // a ∉ Set.range x.2}) ≃ OrderedSample F (n + 1) where
  toFun := fun ⟨x, a⟩ => (x.1, Fin.Embedding.cons x.2 a.property)
  invFun := fun x => ⟨(x.1, Fin.Embedding.tail x.2), ⟨x.2 0, by
    rintro ⟨i, hi⟩
    have he := x.2.injective hi
    exact Fin.succ_ne_zero i he⟩⟩
  left_inv := fun ⟨⟨t, x⟩, a⟩ => rfl
  right_inv := fun x => by
    apply Prod.ext
    · rfl
    · apply Function.Embedding.ext
      intro i
      cases i using Fin.cases <;> rfl

private theorem sampleValues_extend {F : Type*} {n : ℕ}
    (x : OrderedSample F n) (a : {a : F // a ∉ Set.range x.2}) :
    sampleValues (extendSampleEquiv F n ⟨x, a⟩) = Fin.cons a.val (sampleValues x) := by
  exact (Fin.cons_snoc_eq_snoc_cons a.val (fun i : Fin n => x.2 i) x.1).symm

private theorem card_roots_subtype {F : Type*} [Field F] [Fintype F]
    (P : Polynomial F) (hP : P ≠ 0) :
    Nat.card {a : F // P.eval a = 0} ≤ P.natDegree := by
  classical
  rw [Nat.card_eq_fintype_card]
  let f : {a : F // P.eval a = 0} → P.roots.toFinset := fun a =>
    ⟨a.val, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).2 a.property)⟩
  exact (Fintype.card_le_of_injective f
    (fun a b h => Subtype.ext (congrArg (fun x : P.roots.toFinset => (x : F)) h))).trans
    (by rw [Fintype.card_coe]; exact P.roots.toFinset_card_le.trans P.card_roots')

private theorem zeroFibreCount {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 2)) F) :
    Nat.card {x : OrderedSample F (n + 1) // MvPolynomial.eval (sampleValues x) P = 0}
      = ∑ x : OrderedSample F n,
        Nat.card {a : {a : F // a ∉ Set.range x.2} //
          MvPolynomial.eval (Fin.cons a.val (sampleValues x)) P = 0} := by
  classical
  let e₁ : {s : (Σ x : OrderedSample F n, {a : F // a ∉ Set.range x.2}) //
        MvPolynomial.eval (Fin.cons s.2.val (sampleValues s.1)) P = 0} ≃
      {x : OrderedSample F (n + 1) // MvPolynomial.eval (sampleValues x) P = 0} :=
    Equiv.subtypeEquiv (extendSampleEquiv F n) (fun ⟨x, a⟩ => by
      dsimp
      rw [sampleValues_extend])
  let e₂ :
      {s : (Σ x : OrderedSample F n, {a : F // a ∉ Set.range x.2}) //
        MvPolynomial.eval (Fin.cons s.2.val (sampleValues s.1)) P = 0} ≃
      Σ x : OrderedSample F n, {a : {a : F // a ∉ Set.range x.2} //
        MvPolynomial.eval (Fin.cons a.val (sampleValues x)) P = 0} :=
    ⟨fun s => ⟨s.val.1, ⟨s.val.2, s.property⟩⟩,
      fun s => ⟨⟨s.1, s.2.val⟩, s.2.property⟩, fun _ => rfl, fun _ => rfl⟩
  have h := Nat.card_congr (e₂.symm.trans e₁)
  rw [← h]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

private theorem count_orderedSample_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ (n B : ℕ), B ≤ Fintype.card F - (n - 1) →
      ∀ (P : MvPolynomial (Fin (n + 1)) F), P ≠ 0 →
        B * Nat.card {x : OrderedSample F n // MvPolynomial.eval (sampleValues x) P = 0}
          ≤ P.totalDegree * Fintype.card (OrderedSample F n) := by
  intro n
  induction n with
  | zero =>
    intro B hB P hP
    let Q := MvPolynomial.finSuccEquiv F 0 P
    let v : Fin 0 → F := Fin.elim0
    let R := Q.map (MvPolynomial.eval v)
    have hQ : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.2 hP
    have hc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hRlc : MvPolynomial.eval v Q.leadingCoeff ≠ 0 := by
      rw [Q.leadingCoeff.eq_C_of_isEmpty] at hc ⊢
      simpa using hc
    have hR : R ≠ 0 := by
      intro h
      apply hRlc
      change MvPolynomial.eval v (Q.coeff Q.natDegree) = 0
      rw [← Polynomial.coeff_map, ← show R = Q.map (MvPolynomial.eval v) from rfl, h,
        Polynomial.coeff_zero]
    have hdeg : R.natDegree ≤ P.totalDegree := by
      refine (Polynomial.natDegree_map_le).trans ?_
      have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P Q.natDegree hc
      exact (Nat.le_add_left _ _).trans h
    have hf (x : OrderedSample F 0) : sampleValues x = Fin.cons x.1 v := by
      ext i
      rw [show i = Fin.last 0 from Fin.eq_last_of_not_lt (by omega)]
      rfl
    let embed : {x : OrderedSample F 0 // MvPolynomial.eval (sampleValues x) P = 0} →
        {a : F // R.eval a = 0} := fun x => ⟨x.val.1, by
          have hx := x.property
          rw [hf, MvPolynomial.eval_eq_eval_mv_eval'] at hx
          exact hx⟩
    have hcount := Nat.card_le_card_of_injective embed (by
      intro x y hxy
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun a : {a : F // R.eval a = 0} => a.val) hxy
      · apply Function.Embedding.ext
        intro i
        exact Fin.elim0 i)
    have hcount' := (hcount.trans (card_roots_subtype R hR)).trans hdeg
    simpa [card_orderedSample, Nat.mul_comm] using
      Nat.mul_le_mul (show B ≤ Fintype.card F by simpa using hB) hcount'
  | succ n ih =>
    intro B hB P hP
    classical
    let Q := MvPolynomial.finSuccEquiv F (n + 1) P
    let c := Q.leadingCoeff
    let m := Fintype.card F - n
    let a : OrderedSample F n → ℕ := fun x =>
      Nat.card {z : {z : F // z ∉ Set.range x.2} //
        MvPolynomial.eval (Fin.cons z.val (sampleValues x)) P = 0}
    let bad : Finset (OrderedSample F n) :=
      Finset.univ.filter (fun x => MvPolynomial.eval (sampleValues x) c = 0)
    have hQ : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.2 hP
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hdegree : c.totalDegree + Q.natDegree ≤ P.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P Q.natDegree hc
    have hremaining (x : OrderedSample F n) :
        Fintype.card {z : F // z ∉ Set.range x.2} = m := by
      change Fintype.card ↥((Set.range x.2)ᶜ) = m
      rw [Fintype.card_compl_set, Fintype.card_range]
      simp [m]
    have hbound (x : OrderedSample F n) :
        a x ≤ (if x ∈ bad then m else 0) + Q.natDegree := by
      by_cases hx : x ∈ bad
      · simp only [hx, ite_true]
        have h := Nat.card_le_card_of_injective
          (fun z : {z : {z : F // z ∉ Set.range x.2} //
            MvPolynomial.eval (Fin.cons z.val (sampleValues x)) P = 0} => z.val)
          Subtype.val_injective
        exact (h.trans_eq (Nat.card_eq_fintype_card.trans (hremaining x))).trans
          (Nat.le_add_right _ _)
      · simp only [hx, ite_false, zero_add]
        have hcx : MvPolynomial.eval (sampleValues x) c ≠ 0 := by simpa [bad] using hx
        let Qx := Q.map (MvPolynomial.eval (sampleValues x))
        have hQx : Qx ≠ 0 := by
          intro h
          apply hcx
          change MvPolynomial.eval (sampleValues x) (Q.coeff Q.natDegree) = 0
          rw [← Polynomial.coeff_map,
            ← show Qx = Q.map (MvPolynomial.eval (sampleValues x)) from rfl, h,
            Polynomial.coeff_zero]
        let forget : {z : {z : F // z ∉ Set.range x.2} //
            MvPolynomial.eval (Fin.cons z.val (sampleValues x)) P = 0} →
            {z : F // Qx.eval z = 0} := fun z => ⟨z.val.val, by
              simpa only [MvPolynomial.eval_eq_eval_mv_eval'] using z.property⟩
        exact ((Nat.card_le_card_of_injective forget (by
          intro y z hyz
          exact Subtype.ext (Subtype.ext
            (congrArg (fun z : {z : F // Qx.eval z = 0} => z.val) hyz)))).trans
          (card_roots_subtype Qx hQx)).trans Polynomial.natDegree_map_le
    have hcount :
        Nat.card {x : OrderedSample F (n + 1) //
          MvPolynomial.eval (sampleValues x) P = 0} ≤
        m * bad.card + Q.natDegree * Fintype.card (OrderedSample F n) := by
      rw [zeroFibreCount]
      calc
        ∑ x, a x ≤ ∑ x : OrderedSample F n,
            ((if x ∈ bad then m else 0) + Q.natDegree) :=
          Finset.sum_le_sum (fun x _ => hbound x)
        _ = m * bad.card + Q.natDegree * Fintype.card (OrderedSample F n) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp [Nat.mul_comm]
    have hB' : B ≤ m := by simpa [m] using hB
    have hprev : B * bad.card ≤ c.totalDegree * Fintype.card (OrderedSample F n) := by
      have h := ih B (by omega) c hc
      simpa [bad, Nat.card_eq_fintype_card, Fintype.card_subtype] using h
    have hspace : Fintype.card (OrderedSample F (n + 1)) =
        m * Fintype.card (OrderedSample F n) := by
      rw [← Fintype.card_congr (extendSampleEquiv F n), Fintype.card_sigma]
      simp only [hremaining, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]
    calc
      B * Nat.card {x : OrderedSample F (n + 1) //
          MvPolynomial.eval (sampleValues x) P = 0} ≤
          m * (B * bad.card) + Q.natDegree * (B * Fintype.card (OrderedSample F n)) := by
        calc
          B * Nat.card {x : OrderedSample F (n + 1) //
              MvPolynomial.eval (sampleValues x) P = 0} ≤
                B * (m * bad.card + Q.natDegree * Fintype.card (OrderedSample F n)) :=
            Nat.mul_le_mul_left _ hcount
          _ = _ := by ring
      _ ≤ m * (c.totalDegree * Fintype.card (OrderedSample F n)) +
          Q.natDegree * (m * Fintype.card (OrderedSample F n)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hprev)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB'))
      _ = (c.totalDegree + Q.natDegree) * Fintype.card (OrderedSample F (n + 1)) := by
        rw [hspace]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ hdegree

/-- Schwartz–Zippel for uniform sampling of distinct labels and an independent target.
The denominator is the smallest number of labels available at any draw. -/
theorem schwartzZippelWithoutReplacement {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P ≠ 0) :
    (Fintype.card F - (n - 1)) *
        Nat.card {x : OrderedSample F n // MvPolynomial.eval (sampleValues x) P = 0}
      ≤ P.totalDegree * (Fintype.card F * (Fintype.card F).descFactorial n) := by
  rw [← card_orderedSample]
  exact count_orderedSample_zero n _ le_rfl P hP

/-- The probability of an event in a finite uniform experiment, as a rational number. -/
noncomputable def uniformProbability {Ω : Type*} [Fintype Ω] (event : Ω → Prop) : ℚ :=
  (Nat.card {x // event x} : ℚ) / Fintype.card Ω

/-- The proportion of zeros has the determinant-test bound used in Lemma 5. -/
theorem schwartzZippelWithoutReplacement_probability {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hn : n ≤ Fintype.card F)
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P ≠ 0) :
    uniformProbability (fun x : OrderedSample F n => MvPolynomial.eval (sampleValues x) P = 0)
      ≤ (P.totalDegree : ℚ) / (Fintype.card F - (n - 1) : ℕ) := by
  have hp : 0 < Fintype.card F := Fintype.card_pos
  have hden : 0 < Fintype.card F - (n - 1) := by omega
  have hspace : 0 < Fintype.card (OrderedSample F n) := by
    rw [card_orderedSample]
    exact Nat.mul_pos hp (by simpa [Nat.descFactorial_eq_zero_iff_lt] using Nat.not_lt.mpr hn)
  unfold uniformProbability
  apply (div_le_div_iff₀ (by exact_mod_cast hspace) (by exact_mod_cast hden)).2
  have count := schwartzZippelWithoutReplacement P hP
  rw [← card_orderedSample, Nat.mul_comm (Fintype.card F - (n - 1))] at count
  exact_mod_cast count

/-- The first ordered grid label can be dropped without changing relative event counts
on the remaining grid labels and target. -/
theorem orderedSample_suffix_count {F : Type*} [Fintype F] {n : ℕ}
    (event : OrderedSample F n → Prop) :
    Nat.card {x : OrderedSample F (n + 1) // event (x.1, Fin.Embedding.tail x.2)} =
      (Fintype.card F - n) * Nat.card {x : OrderedSample F n // event x} := by
  classical
  let pick := fun x : OrderedSample F n => {a : F // a ∉ Set.range x.2}
  let e : {y : (Σ x, pick x) // event y.1} ≃
      {x : OrderedSample F (n + 1) // event (x.1, Fin.Embedding.tail x.2)} :=
    Equiv.subtypeEquiv (extendSampleEquiv F n) (fun _ => Iff.rfl)
  rw [← Nat.card_congr e, Nat.card_congr (Equiv.subtypeSigmaEquiv pick event)]
  have hremaining (x : OrderedSample F n) : Fintype.card (pick x) = Fintype.card F - n := by
    change Fintype.card ↥((Set.range x.2)ᶜ) = Fintype.card F - n
    rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, hremaining,
    Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- The number of root pairs for a collection of nonzero univariate polynomials in
the uniform independent target, counted with no restrictions on the grid parameter. -/
theorem targetRootUnionCount {F Ω J : Type*} [Field F] [Fintype F] [Fintype Ω] [Fintype J]
    (P : Ω → J → Polynomial F) (d : ℕ)
    (hP : ∀ x j, P x j ≠ 0) (hdegree : ∀ x j, (P x j).natDegree ≤ d) :
    Nat.card {z : Ω × F // ∃ j, (P z.1 j).eval z.2 = 0}
      ≤ Fintype.card Ω * (Fintype.card J * d) := by
  classical
  let roots := fun x j => (P x j).roots.toFinset
  let union := fun x => Finset.univ.biUnion (roots x)
  have hmem (x : Ω) (a : F) : (∃ j, (P x j).eval a = 0) ↔ a ∈ union x := by
    simp only [union, Finset.mem_biUnion, Finset.mem_univ, true_and, roots,
      Multiset.mem_toFinset, Polynomial.mem_roots (hP _ _), Polynomial.IsRoot]
  let e : {z : Ω × F // ∃ j, (P z.1 j).eval z.2 = 0} ≃ Σ x : Ω, union x :=
    ⟨fun z => ⟨z.val.1, ⟨z.val.2, (hmem _ _).1 z.property⟩⟩,
      fun z => ⟨(z.1, z.2.val), (hmem _ _).2 z.2.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc
    ∑ x : Ω, Fintype.card (union x) ≤ ∑ _x : Ω, Fintype.card J * d := by
      apply Finset.sum_le_sum
      intro x _
      rw [Fintype.card_coe]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun j _ =>
        ((P x j).roots.toFinset_card_le.trans (P x j).card_roots').trans (hdegree x j)
    _ = _ := by simp

/-- The binomial bound in Lemma 6, with the support size indexed by `r - k`. -/
theorem multiplicityProfileSumBoundWeighted (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (w : ℚ) (hw : 0 ≤ w) :
    (∑ k ∈ Finset.range r, ((r - 1).choose k : ℚ) * (N.choose (r - k) : ℚ) * w ^ k)
      ≤ (N : ℚ) ^ r / r.factorial * (1 + (w * r) / N) ^ (r - 1) := by
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have hbinom (k : ℕ) (hk : k ≤ r) :
      (N.choose (r - k) : ℚ) * w ^ k ≤
        (N : ℚ) ^ r / r.factorial * ((w * r) / N) ^ k := by
    have hchoose : (N.choose (r - k) : ℚ) ≤
        (N : ℚ) ^ (r - k) / (r - k).factorial := by
      apply (le_div_iff₀ (by positivity)).2
      have h := Nat.descFactorial_le_pow N (r - k)
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm] at h
      exact_mod_cast h
    have hfactorial : (r.factorial : ℚ) ≤ ((r - k).factorial : ℚ) * (r : ℚ) ^ k := by
      exact_mod_cast (calc
        r.factorial = (r - k).factorial * r.descFactorial k :=
          (Nat.factorial_mul_descFactorial hk).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow r k))
    calc
      (N.choose (r - k) : ℚ) * w ^ k ≤
          (N : ℚ) ^ (r - k) / (r - k).factorial * w ^ k :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ ≤ (N : ℚ) ^ (r - k) * ((w * r) ^ k / r.factorial) := by
        have hp : (w ^ k / (r - k).factorial) ≤
            (w * r) ^ k / r.factorial := by
          rw [mul_pow]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          convert mul_le_mul_of_nonneg_left hfactorial
              (show (0 : ℚ) ≤ w ^ k by positivity) using 1; ring
        rw [div_mul_eq_mul_div]
        simpa only [mul_div_assoc] using
          (mul_le_mul_of_nonneg_left hp (show 0 ≤ (N : ℚ) ^ (r - k) by positivity))
      _ = (N : ℚ) ^ r / r.factorial * ((w * r) / N) ^ k := by
        have he : (N : ℚ) ^ r = (N : ℚ) ^ (r - k) * (N : ℚ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        rw [div_pow, he]
        field_simp
  calc
    (∑ k ∈ Finset.range r, ((r - 1).choose k : ℚ) * (N.choose (r - k) : ℚ) * w ^ k) ≤
        ∑ k ∈ Finset.range r, ((N : ℚ) ^ r / r.factorial) *
          (((w * r) / N) ^ k * ((r - 1).choose k : ℚ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := hbinom k (by have := Finset.mem_range.mp hk; omega)
      calc
        _ ≤ ((r - 1).choose k : ℚ) * ((N : ℚ) ^ r / r.factorial *
              ((w * r) / N) ^ k) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    _ = _ := by
      rw [← Finset.mul_sum, add_comm 1, add_pow]
      simp only [one_pow, mul_one, Nat.sub_add_cancel (show 1 ≤ r by omega)]

/-- The binomial bound in Lemma 6, with the support size indexed by `r - k`. -/
theorem multiplicityProfileSumBound (N r : ℕ) (hN : 0 < N) (hr : 0 < r) :
    (∑ k ∈ Finset.range r, ((r - 1).choose k : ℚ) * (N.choose (r - k) : ℚ) * 2 ^ k)
      ≤ (N : ℚ) ^ r / r.factorial * (1 + (2 * r : ℚ) / N) ^ (r - 1) :=
  multiplicityProfileSumBoundWeighted N r hN hr 2 (by norm_num)

/-- Double-count the incidence relation between outcomes and the indices that solve them. -/
theorem sum_card_events {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (events : Ω → Finset I) :
    ∑ x, (events x).card = ∑ i : I, Nat.card {x // i ∈ events x} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  congr 1
  funext x
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The Markov step after Lemma 6, with the count of solutions replaced by the
sum of their individual event counts. -/
theorem projectionTailCount {Ω I L : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    [DecidableEq L] (solutions : Ω → Finset I) (labels : I → Finset L)
    (r cutoff : ℕ) (hlabels : ∀ i, (labels i).card ≤ r) :
    cutoff * Nat.card {x // cutoff ≤ ((solutions x).biUnion labels).card}
      ≤ r * ∑ i : I, Nat.card {x // i ∈ solutions x} := by
  classical
  let weight : Ω → ℕ := fun x => ((solutions x).biUnion labels).card
  let bad := Finset.univ.filter fun x => cutoff ≤ weight x
  have hsum : ∑ x, weight x ≤ r * ∑ x, (solutions x).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ =>
      (Finset.card_biUnion_le_card_mul _ _ _ fun i _ => hlabels i).trans_eq (Nat.mul_comm _ _))
  change cutoff * Nat.card {x // cutoff ≤ weight x} ≤ _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_card_events]
  calc
    cutoff * bad.card = ∑ _x ∈ bad, cutoff := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ bad, weight x := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x, weight x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := hsum

/-- The unordered grid underlying a draw. -/
def sampleGrid {F : Type*} {n : ℕ} (draw : OrderedSample F n) : Finset F :=
  Finset.univ.map draw.2

/-- Every fixed target and unordered grid has exactly `n!` orderings. This
identifies the finite uniform draw used above with the paper's law. -/
theorem orderedSample_gridTarget_count {F : Type*} [Fintype F] {n : ℕ}
    (B : Finset F) (hB : B.card = n) (t : F) :
    Nat.card {draw : OrderedSample F n // draw.1 = t ∧ sampleGrid draw = B} =
      n.factorial := by
  classical
  let identify : {draw : OrderedSample F n // draw.1 = t ∧ sampleGrid draw = B} ≃ (Fin n ≃ B) :=
    ⟨fun ⟨draw, htarget, hgrid⟩ => Equiv.ofBijective
        (fun i => ⟨draw.2 i, by
          rw [← hgrid, sampleGrid]
          exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun _ _ h => draw.2.injective (congrArg (fun b : B => b.val) h),
          fun b => by
            have hb : b.val ∈ sampleGrid draw :=
              (congrArg (fun s : Finset F => b.val ∈ s) hgrid).mpr b.property
            rw [sampleGrid] at hb
            obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hb
            exact ⟨i, Subtype.ext hi⟩⟩,
      fun e => ⟨(t, e.toEmbedding.trans (Function.Embedding.subtype _)), rfl, by
        ext b
        simp only [sampleGrid, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.trans_apply]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property,
          fun hb => ⟨e.symm ⟨b, hb⟩, congrArg (fun y : B => y.val) (e.apply_symm_apply _)⟩⟩⟩,
      fun draw => by
        apply Subtype.ext
        apply Prod.ext draw.property.1.symm
        exact Function.Embedding.ext fun _ => rfl,
      fun e => Equiv.ext fun _ => rfl⟩
  rw [Nat.card_congr identify, Nat.card_eq_fintype_card,
    Fintype.card_equiv (Finset.equivFinOfCardEq hB).symm, Fintype.card_fin]

/-- Restrict the grid labels to any fixed ordered selection of indices. -/
def restrictSample {F : Type*} {j n : ℕ} (select : Fin j ↪ Fin n)
    (draw : OrderedSample F n) : OrderedSample F j :=
  (draw.1, select.trans draw.2)

private noncomputable def restrictionFibreEquiv {F : Type*} {j n : ℕ}
    (select : Fin j ↪ Fin n) :
    OrderedSample F n ≃
      Σ draw : OrderedSample F j, ↥((Set.range select)ᶜ) ↪ ↥((Set.range draw.2)ᶜ) := by
  classical
  let coordinates : Fin j ⊕ ↥((Set.range select)ᶜ) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective select select.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range select))
  let fibres : (Fin n ↪ F) ≃ Σ labels : Fin j ↪ F,
      ↥((Set.range select)ᶜ) ↪ ↥((Set.range labels)ᶜ) :=
    (Equiv.embeddingCongr coordinates.symm (Equiv.refl F)).trans
      Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted
  exact ((Equiv.refl F).prodCongr fibres).trans
    ⟨fun x => ⟨(x.1, x.2.1), x.2.2⟩,
      fun x => (x.1.1, ⟨x.1.2, x.2⟩), fun _ => rfl, fun _ => rfl⟩

private theorem restrictionFibreEquiv_first {F : Type*} {j n : ℕ}
    (select : Fin j ↪ Fin n) (draw : OrderedSample F n) :
    (restrictionFibreEquiv (F := F) select draw).1 = restrictSample select draw := by
  apply Prod.ext
  · rfl
  · apply Function.Embedding.ext
    intro i
    rfl

/-- Every ordered selection of `j` grid labels has the same number of
completions to an ordered grid of size `n`, even when conditioned on the target. -/
theorem restrictionFibreCount {F : Type*} [Fintype F] {j n : ℕ}
    (select : Fin j ↪ Fin n) (event : OrderedSample F j → Prop) :
    Nat.card {x : OrderedSample F n // event (restrictSample select x)} =
      (Fintype.card F - j).descFactorial (n - j) *
        Nat.card {x : OrderedSample F j // event x} := by
  classical
  let fibre := fun x : OrderedSample F j =>
    ↥((Set.range select)ᶜ) ↪ ↥((Set.range x.2)ᶜ)
  let e : {x : OrderedSample F n // event (restrictSample select x)} ≃
      {x : (Σ x, fibre x) // event x.1} :=
    Equiv.subtypeEquiv (restrictionFibreEquiv select) (fun x => by
      rw [restrictionFibreEquiv_first])
  rw [Nat.card_congr e, Nat.card_congr (Equiv.subtypeSigmaEquiv fibre event)]
  have hfibre (x : OrderedSample F j) :
      Fintype.card (fibre x) = (Fintype.card F - j).descFactorial (n - j) := by
    simp only [fibre, Fintype.card_embedding_eq, Fintype.card_compl_set,
      Fintype.card_range, Fintype.card_fin]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, hfibre, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- The target and any ordered selection of grid coordinates have exactly the
original uniform ordered-sampling law at the smaller sample size. -/
theorem restrictionProbability {F : Type*} [Fintype F] {j n : ℕ}
    (select : Fin j ↪ Fin n) (hn : n ≤ Fintype.card F)
    (event : OrderedSample F j → Prop) :
    uniformProbability (event ∘ restrictSample select) = uniformProbability event := by
  classical
  let m := (Fintype.card F - j).descFactorial (n - j)
  have htotal : Fintype.card (OrderedSample F n) =
      m * Fintype.card (OrderedSample F j) := by
    have h := restrictionFibreCount (F := F) select (fun _ => True)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype_true] using h
  have hm : (m : ℚ) ≠ 0 := by
    have h : m ≠ 0 := Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega)
    exact_mod_cast h
  unfold uniformProbability
  change (Nat.card {x : OrderedSample F n // event (restrictSample select x)} : ℚ) / _ = _
  rw [restrictionFibreCount select event, htotal]
  push_cast
  exact mul_div_mul_left _ _ hm

/-- A sampled target and an unordered grid of the required size. -/
abbrev UnorderedSample (F : Type*) (n : ℕ) := F × {B : Finset F // B.card = n}

/-- Forget the order of the grid coordinates and keep the target. -/
def forgetGridOrder {F : Type*} {n : ℕ} (draw : OrderedSample F n) : UnorderedSample F n :=
  (draw.1, ⟨sampleGrid draw, by simp [sampleGrid]⟩)

private theorem forgetGridOrderCount {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (event : UnorderedSample F n → Prop) :
    Nat.card {x : OrderedSample F n // event (forgetGridOrder x)} =
      n.factorial * Nat.card {x : UnorderedSample F n // event x} := by
  classical
  let fibre (b : UnorderedSample F n) := {x : OrderedSample F n // forgetGridOrder x = b}
  let e : {x : OrderedSample F n // event (forgetGridOrder x)} ≃
      {x : Sigma fibre // event x.1} :=
    Equiv.subtypeEquiv (Equiv.sigmaFiberEquiv (forgetGridOrder (F := F) (n := n))).symm
      (fun _ => Iff.rfl)
  have hfibre (b : UnorderedSample F n) : Fintype.card (fibre b) = n.factorial := by
    rw [← Nat.card_eq_fintype_card]
    have h : fibre b ≃ {draw : OrderedSample F n // draw.1 = b.1 ∧ sampleGrid draw = b.2.val} :=
      Equiv.subtypeEquivProp (funext fun x => propext (by
        unfold forgetGridOrder
        rw [Prod.mk.injEq, Subtype.mk_eq_mk]))
    rw [Nat.card_congr h, orderedSample_gridTarget_count _ b.2.property]
  rw [Nat.card_congr e, Nat.card_congr (Equiv.subtypeSigmaEquiv fibre event)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, hfibre, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- The uniform ordered sample pushes forward to the uniform unordered
sample, jointly with the independent target. -/
theorem forgetGridOrderProbability {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (event : UnorderedSample F n → Prop) :
    uniformProbability (event ∘ forgetGridOrder) = uniformProbability event := by
  classical
  have htotal : Fintype.card (OrderedSample F n) =
      n.factorial * Fintype.card (UnorderedSample F n) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype_true] using
      (forgetGridOrderCount (F := F) (n := n) (fun _ => True))
  unfold uniformProbability
  change (Nat.card {x : OrderedSample F n // event (forgetGridOrder x)} : ℚ) / _ = _
  rw [forgetGridOrderCount event, htotal]
  push_cast
  exact mul_div_mul_left _ _ (by positivity)

/-- The possible magnitudes of the signed count on a single repeated label. -/
def signedMagnitudes (m : ℕ) : Finset ℕ :=
  Finset.univ.image fun s : Fin m → Bool =>
    (∑ i, if s i then (1 : ℤ) else -1).natAbs

/-- The number of possible absolute signed coefficients on a label occurring
`m` times is at most `2^(m-1)`. Global sign reversal leaves the magnitude unchanged. -/
theorem signedMagnitudeCount (m : ℕ) (hm : 0 < m) :
    (signedMagnitudes m).card ≤ 2 ^ (m - 1) := by
  unfold signedMagnitudes
  cases m with
  | zero => omega
  | succ n =>
    let magnitude := fun s : Fin (n + 1) → Bool =>
      (∑ i, if s i then (1 : ℤ) else -1).natAbs
    have hneg (s : Fin (n + 1) → Bool) : magnitude (fun i => !(s i)) = magnitude s := by
      unfold magnitude
      have ht : (∑ i, if !(s i) then (1 : ℤ) else -1) =
          -(∑ i, if s i then (1 : ℤ) else -1) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun i _ => by cases s i <;> simp)
      rw [ht, Int.natAbs_neg]
    have htail (s : Fin (n + 1) → Bool) (h : s 0 = true) :
        Fin.cons true (Fin.tail s) = s := by simpa only [h] using Fin.cons_self_tail s
    have hsubset : Finset.univ.image magnitude ⊆
        Finset.univ.image (fun s : Fin n → Bool => magnitude (Fin.cons true s)) := by
      intro z hz
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
      by_cases h : s 0 = true
      · exact Finset.mem_image.mpr ⟨Fin.tail s, Finset.mem_univ _, congrArg magnitude (htail s h)⟩
      · have h' : (!(s 0)) = true := by simpa using h
        exact Finset.mem_image.mpr ⟨Fin.tail (fun i => !(s i)), Finset.mem_univ _,
          (congrArg magnitude (htail (fun i => !(s i)) h')).trans (hneg s)⟩
    exact (Finset.card_le_card hsubset).trans ((Finset.card_image_le).trans_eq (by simp))

private theorem compositionBarsCard (r : ℕ) (hr : 0 < r)
    (s : Finset (Fin (r - 1))) :
    ((compositionAsSetEquiv r).symm s).length = s.card + 1 := by
  let emb : Fin (r - 1) ↪ Fin (r + 1) := ⟨fun i => ⟨i.val + 1, by omega⟩,
    fun i j h => Fin.ext (by
      have he := congrArg (fun z : Fin (r + 1) => z.val) h
      change i.val + 1 = j.val + 1 at he
      omega)⟩
  have hcast (i : Fin (r - 1)) : (emb i).val = i.val + 1 := rfl
  have hboundaries :
      ((compositionAsSetEquiv r).symm s).boundaries =
        insert 0 (insert (Fin.last r) (s.map emb)) := by
    ext i
    simp only [compositionAsSetEquiv, Equiv.coe_fn_symm_mk,
      Set.toFinset_ofPred, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_map, exists_prop, emb]
    apply or_congr_right
    apply or_congr_right
    constructor
    · rintro ⟨j, hj, he⟩
      exact ⟨j, hj, Fin.ext he.symm⟩
    · rintro ⟨j, hj, he⟩
      exact ⟨j, hj, (congrArg Fin.val he).symm⟩
  have hLast : Fin.last r ∉ s.map emb := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have he := congrArg (fun z : Fin (r + 1) => z.val) hi
    rw [hcast, Fin.val_last] at he
    omega
  have hZero : (0 : Fin (r + 1)) ∉ insert (Fin.last r) (s.map emb) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · have h' := congrArg Fin.val h
      simp at h'
      omega
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      have he := congrArg (fun z : Fin (r + 1) => z.val) hi
      rw [hcast, Fin.val_zero] at he
      omega
  simp [CompositionAsSet.length, hboundaries, Finset.card_insert_of_notMem hZero,
    Finset.card_insert_of_notMem hLast]

/-- The number of ordered positive multiplicity lists of sum `r` and length
`j` is the stars-and-bars coefficient in Lemma 6. -/
theorem cardCompositionLength (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    Nat.card {c : Composition r // c.length = j} = (r - 1).choose (j - 1) := by
  classical
  let e := (compositionEquiv r).trans (compositionAsSetEquiv r)
  have hlength (s : Finset (Fin (r - 1))) : (e.symm s).length = s.card + 1 := by
    change (((compositionAsSetEquiv r).symm s).toComposition).length = _
    rw [CompositionAsSet.toComposition_length, compositionBarsCard r hr]
  let e₁ : {s : Finset (Fin (r - 1)) // s.card = j - 1} ≃ {c : Composition r // c.length = j} :=
    Equiv.subtypeEquiv e.symm (fun s => by rw [hlength]; omega)
  let e₂ : {s : Finset (Fin (r - 1)) // s.card = j - 1} ≃
      ↥((Finset.univ : Finset (Fin (r - 1))).powersetCard (j - 1)) :=
    Equiv.subtypeEquivProp (funext fun s => propext (by simp))
  rw [← Nat.card_congr e₁, Nat.card_congr e₂, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem power_mul_one_sub_le_one (x : ℚ) (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n * (1 - n * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    calc
      (1 + x) ^ n * ((1 + x) * (1 - ((n : ℚ) + 1) * x)) ≤
          (1 + x) ^ n * (1 - n * x) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hx2 : 0 ≤ ((n : ℚ) + 1) * x ^ 2 := by positivity
        linarith only [hx2, show (1 + x) * (1 - ((n : ℚ) + 1) * x) =
          1 - n * x - ((n : ℚ) + 1) * x ^ 2 by ring]
      _ ≤ _ := ih

/-- An elementary finite bound on the binomial factor used in the sampling estimates. -/
theorem oneAddPow_le_two (x : ℚ) (hx : 0 ≤ x) (n : ℕ)
    (hsmall : (n : ℚ) * x ≤ 1 / 2) : (1 + x) ^ n ≤ 2 := by
  have hpos : (0 : ℚ) ≤ (1 + x) ^ n := by positivity
  have h := (mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - (n : ℚ) * x by linarith) hpos).trans
    (power_mul_one_sub_le_one x hx n)
  linarith

/-- The weighted profile sum is at most twice the distinct-label scale
under the corresponding size condition for the profile weight. -/
theorem multiplicityProfileSumBoundTwoWeighted (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (w : ℕ) (hlarge : 2 * w * r * (r - 1) ≤ N) :
    (∑ k ∈ Finset.range r, ((r - 1).choose k : ℚ) * (N.choose (r - k) : ℚ) * (w : ℚ) ^ k)
      ≤ 2 * ((N : ℚ) ^ r / r.factorial) := by
  apply (multiplicityProfileSumBoundWeighted N r hN hr w (by positivity)).trans
  rw [mul_comm 2 ((N : ℚ) ^ r / r.factorial)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply oneAddPow_le_two (((w : ℚ) * (r : ℚ)) / N) (by positivity) (r - 1)
  have hh : (2 : ℚ) * w * r * ((r - 1 : ℕ) : ℚ) ≤ N := by exact_mod_cast hlarge
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have haux : ((r - 1 : ℕ) : ℚ) * ((w : ℚ) * (r : ℚ)) ≤ (1 / 2 : ℚ) * N := by
    nlinarith only [hh]
  simpa only [mul_div_assoc] using (div_le_iff₀ hNQ).mpr haux

/-- The weighted profile sum is at most twice the distinct-label scale
whenever the grid is at least `4r(r-1)`. -/
theorem multiplicityProfileSumBoundTwo (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (hlarge : 4 * r * (r - 1) ≤ N) :
    (∑ k ∈ Finset.range r, ((r - 1).choose k : ℚ) * (N.choose (r - k) : ℚ) * 2 ^ k)
      ≤ 2 * ((N : ℚ) ^ r / r.factorial) :=
  multiplicityProfileSumBoundTwoWeighted N r hN hr 2 (by simpa using hlarge)

/-- Uniform-probability form of the projection count and Markov bound. -/
theorem projectionTailProbability {Ω I L : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype I] [DecidableEq I] [DecidableEq L] (solutions : Ω → Finset I)
    (labels : I → Finset L) (r cutoff : ℕ) (hc : 0 < cutoff)
    (hlabels : ∀ i, (labels i).card ≤ r) :
    uniformProbability (fun x => cutoff ≤ ((solutions x).biUnion labels).card)
      ≤ (r : ℚ) / cutoff * ∑ i : I, uniformProbability (fun x => i ∈ solutions x) := by
  classical
  have hspace : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hcQ : (0 : ℚ) < cutoff := by exact_mod_cast hc
  have hnatural := projectionTailCount solutions labels r cutoff hlabels
  unfold uniformProbability
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hspace).2
  rw [mul_assoc, div_mul_cancel₀ _ hspace.ne']
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hcQ).2
  rw [mul_comm _ (cutoff : ℚ)]
  exact_mod_cast hnatural

/-- A multiset pattern has a support subset of ordered grid positions and a
positive multiplicity list indexed by that subset in increasing order. -/
abbrev GridProfile (N r : ℕ) (k : Fin r) :=
  ↥((Finset.univ : Finset (Fin N)).powersetCard (r - k.val)) ×
    {c : Composition r // c.length = r - k.val}

/-- The number of multiset patterns with exactly `r-k` distinct labels. -/
theorem cardGridProfile (N r : ℕ) (k : Fin r) :
    Nat.card (GridProfile N r k) = N.choose (r - k.val) * (r - 1).choose k.val := by
  classical
  have hk : k.val < r := k.isLt
  have h := cardCompositionLength r (r - k.val) (by omega) (by omega)
  rw [Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, h, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have he : r - k.val - 1 = r - 1 - k.val := by omega
  rw [he, Nat.choose_symm (show k.val ≤ r - 1 by omega)]

/-- Finish the projection-tail estimate from the per-profile signed-lift
probability bounds. The per-profile geometric estimate is an explicit hypothesis. -/
theorem profileProjectionTailWeighted {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (w : ℕ) (hlarge : 2 * w * r * (r - 1) ≤ N)
    (solutions : Ω → Finset (Σ k : Fin r, GridProfile N r k))
    (p : ℚ) (hp : 0 < p) (A : ℚ) (hA : 0 ≤ A)
    (perProfile : ∀ i : Σ k : Fin r, GridProfile N r k,
      uniformProbability (fun x => i ∈ solutions x) ≤ (A / p) * (w : ℚ) ^ i.1.val) :
    uniformProbability (fun x => r ^ 4 ≤
      ((solutions x).biUnion (fun i => i.2.1.val)).card)
        ≤ (2 * A * ((N : ℚ) ^ r / r.factorial / p)) / (r : ℚ) ^ 3 := by
  classical
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
  have countLabels (i : Σ k : Fin r, GridProfile N r k) : i.2.1.val.card ≤ r := by
    exact (Finset.mem_powersetCard.mp i.2.1.property).2.le.trans (Nat.sub_le _ _)
  have hsum :
      (∑ i : Σ k : Fin r, GridProfile N r k, (A / p) * (w : ℚ) ^ i.1.val) =
        (A / p) * ∑ k ∈ Finset.range r,
          ((r - 1).choose k : ℚ) * (N.choose (r - k) : ℚ) * (w : ℚ) ^ k := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    change (∑ _ : GridProfile N r k, A / p * (w : ℚ) ^ k.val) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have he := cardGridProfile N r k
    rw [Nat.card_eq_fintype_card] at he
    rw [he, Nat.cast_mul]
    ring
  calc
    uniformProbability (fun x => r ^ 4 ≤ ((solutions x).biUnion (fun i => i.2.1.val)).card) ≤
        (r : ℚ) / (r ^ 4 : ℕ) * ∑ i, uniformProbability (fun x => i ∈ solutions x) :=
      projectionTailProbability solutions (fun i => i.2.1.val) r (r ^ 4) (by positivity)
        countLabels
    _ ≤ (r : ℚ) / (r ^ 4 : ℕ) *
        ∑ i : Σ k : Fin r, GridProfile N r k, (A / p) * (w : ℚ) ^ i.1.val :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => perProfile i) (by positivity)
    _ ≤ (r : ℚ) / (r ^ 4 : ℕ) * ((A / p) * (2 * ((N : ℚ) ^ r / r.factorial))) := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (multiplicityProfileSumBoundTwoWeighted N r hN hr w hlarge) (by positivity)) (by positivity)
    _ = _ := by
      push_cast
      field_simp

theorem profileProjectionTail {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (hlarge : 4 * r * (r - 1) ≤ N)
    (solutions : Ω → Finset (Σ k : Fin r, GridProfile N r k))
    (p : ℚ) (hp : 0 < p) (A : ℚ) (hA : 0 ≤ A)
    (perProfile : ∀ i : Σ k : Fin r, GridProfile N r k,
      uniformProbability (fun x => i ∈ solutions x) ≤ (A / p) * 2 ^ i.1.val) :
    uniformProbability (fun x => r ^ 4 ≤
      ((solutions x).biUnion (fun i => i.2.1.val)).card)
        ≤ (2 * A * ((N : ℚ) ^ r / r.factorial / p)) / (r : ℚ) ^ 3 :=
  profileProjectionTailWeighted N r hN hr 2 (by simpa using hlarge) solutions p hp A hA perProfile

/-- A finite replacement for the use of `L^j/(p)_j = 1 + o(1)` in Lemma 6. -/
theorem pointCountFactorBound (p L r j : ℕ) (hp : r < p) (hL : p - r ≤ L)
    (hj : j ≤ r) (hsmall : 2 * r * (L - (p - r)) ≤ p - r) :
    L ^ j ≤ 2 * p.descFactorial j := by
  let base : ℚ := (p - r : ℕ)
  let x : ℚ := ((L - (p - r) : ℕ) : ℚ) / base
  have hbase : 0 < base := by
    dsimp only [base]
    exact_mod_cast (Nat.sub_pos_of_lt hp)
  have hx : 0 ≤ x := div_nonneg (by positivity) hbase.le
  have hsmallQ : (2 : ℚ) * r * (L - (p - r) : ℕ) ≤ base := by
    dsimp only [base]
    exact_mod_cast hsmall
  have hjQ : (j : ℚ) ≤ r := by exact_mod_cast hj
  have hsmallR : (r : ℚ) * x ≤ 1 / 2 := by
    dsimp only [x]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hbase).mpr (by nlinarith only [hsmallQ])
  have hpow := oneAddPow_le_two x hx j
    ((mul_le_mul_of_nonneg_right hjQ hx).trans hsmallR)
  have hbasepow : (p - r) ^ j ≤ p.descFactorial j :=
    (Nat.pow_le_pow_left (show p - r ≤ p + 1 - j by omega) _).trans
      (Nat.pow_sub_le_descFactorial p j)
  have hbasepowQ : base ^ j ≤ (p.descFactorial j : ℚ) := by
    dsimp only [base]
    exact_mod_cast hbasepow
  have hLQ : (L : ℚ) = (1 + x) * base := by
    dsimp only [x]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hbase.ne']
    dsimp only [base]
    exact_mod_cast (Nat.add_sub_cancel' hL).symm
  have hout : (L : ℚ) ^ j ≤ 2 * (p.descFactorial j : ℚ) := by
    rw [hLQ, mul_pow]
    exact mul_le_mul hpow hbasepowQ (by positivity) (by positivity)
  exact_mod_cast hout

/-- Convert the two raw point-count bounds in Lemma 6 to `6/p` on the
exact ordered sample space. The geometric count remains a hypothesis. -/
theorem perMagnitudeProbabilityBound {F : Type*} [Fintype F] {j r L : ℕ}
    (event : OrderedSample F j → Prop)
    (hj : 0 < j) (hL : L ^ j ≤ 2 * (Fintype.card F).descFactorial j)
    (hsmall : 2 ^ (j + 1) * r ^ 2 ≤ L)
    (hcount : Nat.card {x // event x} ≤ 2 * L ^ j + 2 ^ (j + 1) * r ^ 2 * L ^ (j - 1)) :
    uniformProbability event ≤ 6 / (Fintype.card F : ℚ) := by
  have hmixed : 2 ^ (j + 1) * r ^ 2 * L ^ (j - 1) ≤ L ^ j := by
    calc
      _ ≤ L * L ^ (j - 1) := Nat.mul_le_mul_right _ hsmall
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hj)]
  have hraw : Nat.card {x // event x} ≤ 6 * (Fintype.card F).descFactorial j := by
    omega
  unfold uniformProbability
  rw [card_orderedSample, Nat.cast_mul, mul_comm (Fintype.card F : ℚ), ← div_div]
  by_cases ha : (Fintype.card F).descFactorial j = 0
  · simp only [ha, Nat.cast_zero, div_zero, zero_div]
    positivity
  · have haQ : (0 : ℚ) < (Fintype.card F).descFactorial j := by
      exact_mod_cast (Nat.pos_of_ne_zero ha)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ haQ).2
    exact_mod_cast hraw

/-- A nonempty fibre of multiplication by an integer is a translate of its
kernel. This bound applies even if the ambient point group is infinite. -/
theorem integerMultiplicationFibreCount {G : Type*} [AddCommGroup G] (m : ℤ) (T : G) :
    Nat.card {x : G // m • x = T} ≤ Nat.card {x : G // m • x = 0} := by
  classical
  by_cases h : Nonempty {x : G // m • x = T}
  · let a := Classical.choice h
    let e : {x : G // m • x = T} ≃ {x : G // m • x = 0} :=
      ⟨fun x => ⟨x.val - a.val, by rw [zsmul_sub, x.property, a.property, sub_self]⟩,
        fun x => ⟨x.val + a.val, by rw [zsmul_add, x.property, a.property, zero_add]⟩,
        fun x => Subtype.ext (sub_add_cancel _ _),
        fun x => Subtype.ext (add_sub_cancel_right _ _)⟩
    exact (Nat.card_congr e).le
  · have hempty : IsEmpty {x : G // m • x = T} := ⟨fun x => h ⟨x⟩⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty)]
    exact Nat.zero_le _

/-- Cardinality estimate for the tuples in a mixed group-type case with
one selected coordinate subject to a multiplication equation. -/
theorem oneCoordinateConstraintCount {j : ℕ} (pivot : Fin j)
    (Lift : Fin j → Type*) [∀ i, Fintype (Lift i)]
    (eqn : (∀ i : {i : Fin j // i ≠ pivot}, Lift i.val) → Lift pivot → Prop)
    (L M : ℕ) (hsize : ∀ i, Fintype.card (Lift i) ≤ L)
    (hfibre : ∀ rest, Nat.card {z : Lift pivot // eqn rest z} ≤ M) :
    Nat.card {x : ∀ i, Lift i // eqn (fun i => x i.val) (x pivot)}
      ≤ M * L ^ (j - 1) := by
  classical
  let rest := (∀ i : {i : Fin j // i ≠ pivot}, Lift i.val)
  let e : {x : ∀ i, Lift i // eqn (fun i => x i.val) (x pivot)} ≃ Σ y : rest,
      {z : Lift pivot // eqn y z} :=
    (Equiv.subtypeEquiv ((Equiv.piSplitAt pivot Lift).trans (Equiv.prodComm _ _))
      (q := fun z : rest × Lift pivot => eqn z.1 z.2) (fun _ => Iff.rfl)).trans
      (Equiv.subtypeProdEquivSigmaSubtype eqn)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hrest : Fintype.card rest ≤ L ^ (j - 1) := by
    change Fintype.card (∀ i : {i : Fin j // i ≠ pivot}, Lift i.val) ≤ _
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _i : {i : Fin j // i ≠ pivot}, L :=
        Finset.prod_le_prod (fun i _ => hsize i.val)
      _ = _ := by simp [Fintype.card_subtype_compl]
  calc
    _ ≤ ∑ _ : rest, M := Finset.sum_le_sum fun y _ => by
      simpa only [Nat.card_eq_fintype_card] using hfibre y
    _ = M * Fintype.card rest := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left M hrest

/-- Count grid-and-target outcomes from a collection of lift descriptions.
Repeated abscissas among descriptions only decrease the number of outcomes. -/
theorem countLiftCover {Ω Record I : Type*} [Fintype I]
    (event : Ω → Prop) (observe : Ω ↪ Record)
    (Lift : I → Type*) [∀ i, Fintype (Lift i)] (encode : ∀ i, Lift i → Record)
    (hcover : ∀ x, event x → ∃ i w, encode i w = observe x) :
    Nat.card {x // event x} ≤ ∑ i, Fintype.card (Lift i) := by
  classical
  let record : (Σ i, Lift i) → Record := fun w => encode w.1 w.2
  let out : {x // event x} → Set.range record := fun x =>
    ⟨observe x.val, by
      obtain ⟨i, w, hw⟩ := hcover x.val x.property
      exact ⟨⟨i, w⟩, hw⟩⟩
  have : Finite (Set.range record) :=
    Finite.of_surjective (Set.rangeFactorization record) Set.rangeFactorization_surjective
  have h₁ := Nat.card_le_card_of_injective out (by
    intro x y he
    exact Subtype.ext (observe.injective
      (congrArg (fun z : Set.range record => z.val) he)))
  have h₂ := Nat.card_le_card_of_surjective (Set.rangeFactorization record)
    Set.rangeFactorization_surjective
  exact (h₁.trans h₂).trans_eq (by simp [Nat.card_eq_fintype_card, Fintype.card_sigma])

/-- The raw per-magnitude bound from the two homogeneous choices and the
mixed type-vector/opposite-group choices. The data encode the lift cover,
which is supplied by the elliptic-curve argument. -/
theorem signedLiftRawCount {F : Type*} {j r L : ℕ}
    (event : OrderedSample F j → Prop)
    (Lift : Sum Bool ((Fin j → Bool) × Bool) → Type*) [∀ i, Fintype (Lift i)]
    (encode : ∀ i, Lift i → F × (Fin j → F))
    (hcover : ∀ x, event x → ∃ i w, encode i w = (x.1, (x.2 : Fin j → F)))
    (hpure : ∀ b, Fintype.card (Lift (.inl b)) ≤ L ^ j)
    (hmixed : ∀ s, Fintype.card (Lift (.inr s)) ≤ r ^ 2 * L ^ (j - 1)) :
    Nat.card {x // event x} ≤ 2 * L ^ j + 2 ^ (j + 1) * r ^ 2 * L ^ (j - 1) := by
  classical
  let observe : OrderedSample F j ↪ F × (Fin j → F) :=
    ⟨fun x => (x.1, x.2), fun x y h =>
      Prod.ext (congrArg (fun z : F × (Fin j → F) => z.1) h) (Function.Embedding.ext
        (congrFun (congrArg (fun z : F × (Fin j → F) => z.2) h)))⟩
  apply (countLiftCover event observe Lift encode hcover).trans
  rw [Fintype.sum_sum_type]
  calc
    _ ≤ (∑ _ : Bool, L ^ j) + ∑ _ : (Fin j → Bool) × Bool, r ^ 2 * L ^ (j - 1) :=
      Nat.add_le_add (Finset.sum_le_sum (fun b _ => hpure b))
        (Finset.sum_le_sum (fun s _ => hmixed s))
    _ = _ := by simp [pow_succ, Nat.mul_assoc]

/-- A point fixed and anti-fixed by Frobenius is zero if the rational
subgroup has odd order. -/
theorem fixedAndAntifixed_eq_zero {G : Type*} [AddCommGroup G]
    (rational : AddSubgroup G) (hOdd : Odd (Nat.card rational)) (φ : G →+ G)
    (P : G) (hRational : P ∈ rational) (hfixed : φ P = P) (hanti : φ P = -P) :
    P = 0 := by
  have hTwo : (2 : ℕ) • P = 0 := by
    rw [two_nsmul]
    calc
      P + P = φ P + P := congrArg (· + P) hfixed.symm
      _ = 0 := by rw [hanti, neg_add_cancel]
  have hgcd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hTwo)
    (rational.addOrderOf_dvd_natCard hRational)
  rw [hOdd.coprime_two_left.gcd_eq_one, Nat.dvd_one] at hgcd
  exact AddMonoid.addOrderOf_eq_one_iff.mp hgcd

/-- The product bound for all independent magnitude choices of a fixed
positive multiplicity profile. -/
theorem magnitudeProfileCount {j r : ℕ} (m : Fin j → ℕ)
    (hpositive : ∀ i, 0 < m i) (hsum : ∑ i, m i = r) :
    Fintype.card (∀ i : Fin j, ↥(signedMagnitudes (m i))) ≤ 2 ^ (r - j) := by
  classical
  have hsum' : (∑ i, (m i - 1)) + j = r := by
    calc
      (∑ i, (m i - 1)) + j = (∑ i, (m i - 1)) + ∑ _i : Fin j, (1 : ℕ) := by simp
      _ = ∑ i, (m i - 1 + 1) := Finset.sum_add_distrib.symm
      _ = ∑ i, m i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hpositive i)
      _ = r := hsum
  have hpow : (∑ i, (m i - 1)) = r - j := by omega
  rw [Fintype.card_pi]
  calc
    (∏ i, Fintype.card ↥(signedMagnitudes (m i))) ≤ ∏ i, 2 ^ (m i - 1) :=
      Finset.prod_le_prod fun i _ => by
        rw [Fintype.card_coe]
        exact signedMagnitudeCount _ (hpositive i)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, hpow]

/-- Sum the geometric per-magnitude probability across all possible
magnitudes of a fixed multiplicity profile. -/
theorem profileProbabilityOfMagnitudes {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {j r : ℕ} (m : Fin j → ℕ) (hpositive : ∀ i, 0 < m i) (hsum : ∑ i, m i = r)
    (E : (∀ i : Fin j, ↥(signedMagnitudes (m i))) → Ω → Prop)
    (C : ℚ) (hC : 0 ≤ C) (perMagnitude : ∀ a, uniformProbability (E a) ≤ C) :
    uniformProbability (fun x => ∃ a, E a x) ≤ C * 2 ^ (r - j) := by
  classical
  let I := ∀ i : Fin j, ↥(signedMagnitudes (m i))
  let Lift := fun a : I => {x : Ω // E a x}
  have hcover : ∀ x : Ω, (∃ a, E a x) →
      ∃ a : I, ∃ w : Lift a, w.val = (Function.Embedding.refl Ω) x := by
    rintro x ⟨a, h⟩
    exact ⟨a, ⟨x, h⟩, rfl⟩
  have hspace : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hQ : uniformProbability (fun x => ∃ a, E a x) ≤
      ∑ a : I, uniformProbability (E a) := by
    unfold uniformProbability
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hspace.le
    have h := countLiftCover (fun x => ∃ a, E a x)
      (Function.Embedding.refl Ω) Lift (fun _ w => w.val) hcover
    simpa only [Nat.cast_sum, Nat.card_eq_fintype_card] using (show
      (Nat.card {x // ∃ a, E a x} : ℚ) ≤ ((∑ a : I, Fintype.card (Lift a) : ℕ) : ℚ)
      by exact_mod_cast h)
  calc
    _ ≤ ∑ a : I, uniformProbability (E a) := hQ
    _ ≤ ∑ _a : I, C := Finset.sum_le_sum fun a _ => perMagnitude a
    _ = C * Fintype.card I := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast magnitudeProfileCount m hpositive hsum) hC

/-- In a mixed lift whose target is in the first subgroup, the second
subgroup contribution vanishes. -/
theorem oppositeSummandZero {G : Type*} [AddCommGroup G] (A B : AddSubgroup G)
    (disjoint : Disjoint A B) (a b : G) (ha : a ∈ A) (hb : b ∈ B) (hab : a + b ∈ A) :
    b = 0 := by
  have hbA : b ∈ A := by
    have hsub := A.sub_mem hab ha
    simpa [add_comm a b] using hsub
  have hz : b ∈ (⊥ : AddSubgroup G) := disjoint.le_bot ⟨hbA, hb⟩
  simpa using hz

/-- Per-profile probability on the original full-grid law. Only the raw
geometric count for each magnitude vector is needed on the restricted law. -/
theorem profileProbabilityInOriginalLaw {F : Type*} [Fintype F] [Nonempty F]
    {j n r L : ℕ} (select : Fin j ↪ Fin n) (hn : n ≤ Fintype.card F) (hj : 0 < j)
    (m : Fin j → ℕ) (hpositive : ∀ i, 0 < m i) (hsum : ∑ i, m i = r)
    (E : (∀ i : Fin j, ↥(signedMagnitudes (m i))) → OrderedSample F j → Prop)
    (hL : L ^ j ≤ 2 * (Fintype.card F).descFactorial j)
    (hsmall : 2 ^ (j + 1) * r ^ 2 ≤ L)
    (hgeo : ∀ a, Nat.card {x // E a x} ≤
      2 * L ^ j + 2 ^ (j + 1) * r ^ 2 * L ^ (j - 1)) :
    uniformProbability (fun x : OrderedSample F n => ∃ a, E a (restrictSample select x)) ≤
      (6 / (Fintype.card F : ℚ)) * 2 ^ (r - j) := by
  have hselect : j ≤ n := by simpa using Fintype.card_le_of_embedding select
  have hjp := hselect.trans hn
  have hspace : 0 < Fintype.card (OrderedSample F j) := by
    rw [card_orderedSample]
    apply Nat.mul_pos Fintype.card_pos
    exact Nat.pos_of_ne_zero (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr hjp))
  have : Nonempty (OrderedSample F j) := Fintype.card_pos_iff.mp hspace
  change uniformProbability ((fun x => ∃ a, E a x) ∘ restrictSample select) ≤ _
  rw [restrictionProbability select hn]
  exact profileProbabilityOfMagnitudes m hpositive hsum E _ (by positivity) (fun a =>
    perMagnitudeProbabilityBound (E a) hj hL hsmall (hgeo a))


/-- The smallest grid size in the theorem. -/
def paperGridSize (r : ℕ) : ℕ := r * 2 ^ (r - 1)

/-- An integer upper bound on the real Hasse upper bound. -/
def paperHasseUpper (p : ℕ) : ℕ := p + 3 + 2 * p.sqrt

theorem paperHasseUpper_of_real (p q : ℕ)
    (hq : (q : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt p) : q ≤ paperHasseUpper p := by
  have hs : Real.sqrt (p : ℝ) ≤ ((p.sqrt + 1 : ℕ) : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · exact_mod_cast (Nat.sqrt_lt'.mp (Nat.lt_succ_self p.sqrt)).le
  have hres : (q : ℝ) ≤ (paperHasseUpper p : ℝ) := by
    unfold paperHasseUpper
    push_cast
    push_cast at hs
    linarith
  exact_mod_cast hres

private theorem fourMul_le_twoPow {k : ℕ} (hk : 4 ≤ k) : 4 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- The bounded-density assumption, with any natural upper bound `C`,
supplies all size and growth inequalities once `r ≥ max 5 C`. -/
theorem paperDensityGuards (p r C : ℕ) (hr : 5 ≤ r) (hC : C ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * p) :
    4 * r * (r - 1) ≤ paperGridSize r ∧
    paperGridSize r ≤ p ∧
    64 * r ^ 2 ≤ p ∧
    2 ^ (r + 1) * r ^ 2 ≤ p := by
  let d := (2 : ℕ) ^ (r - 1)
  have hd : 4 * (r - 1) ≤ d := fourMul_le_twoPow (by omega)
  have hrd : r ≤ d := by omega
  have hdp : 0 < d := by positivity
  have hdensity : r ^ r * d ^ r ≤ C * r.factorial * p := by
    simpa only [paperGridSize, mul_pow, d] using density
  have hscaled : C * r.factorial * p ≤ r ^ r * (d * p) := by
    calc
      C * r.factorial * p = r.factorial * (C * p) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.factorial_le_pow r)
        (Nat.mul_le_mul_right p (hC.trans hrd))
  have hsmall : d ^ r ≤ d * p :=
    Nat.le_of_mul_le_mul_left (hdensity.trans hscaled) (by positivity)
  have hpred : d ^ (r - 1) ≤ p := by
    have hpow : d ^ r = d * d ^ (r - 1) := by
      calc
        d ^ r = d ^ ((r - 1) + 1) := by congr; omega
        _ = _ := pow_succ' _ _
    rw [hpow] at hsmall
    exact Nat.le_of_mul_le_mul_left hsmall hdp
  have h4 : d ^ 4 ≤ p :=
    (Nat.pow_le_pow_right hdp (show 4 ≤ r - 1 by omega)).trans hpred
  have hd2 : d ^ 2 ≤ p :=
    (Nat.pow_le_pow_right hdp (by decide : 2 ≤ 4)).trans h4
  have hdr2 : r ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hrd _
  have h64 : 64 ≤ d ^ 2 := by
    change (2 : ℕ) ^ 6 ≤ ((2 : ℕ) ^ (r - 1)) ^ 2
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hdeg : 2 ^ (r + 1) ≤ d ^ 2 := by
    dsimp only [d]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlarge (c : ℕ) (hc : c ≤ d ^ 2) : c * r ^ 2 ≤ p :=
    calc
      c * r ^ 2 ≤ d ^ 2 * d ^ 2 := Nat.mul_le_mul hc hdr2
      _ = d ^ 4 := by ring
      _ ≤ p := h4
  refine ⟨?_, ?_, hlarge 64 h64, hlarge _ hdeg⟩
  · change 4 * r * (r - 1) ≤ r * d
    simpa only [mul_comm 4 r, mul_assoc] using Nat.mul_le_mul_left r hd
  · change r * d ≤ p
    calc
      r * d ≤ d * d := Nat.mul_le_mul_right d hrd
      _ = d ^ 2 := (pow_two d).symm
      _ ≤ p := hd2

/-- The explicit integer Hasse upper bound satisfies the finite ratio
condition used by the falling-factorial count. -/
theorem paperHasseGuard (p r : ℕ) (hr : 5 ≤ r) (hp : 64 * r ^ 2 ≤ p) :
    r < p ∧ p - r ≤ paperHasseUpper p ∧
      2 * r * (paperHasseUpper p - (p - r)) ≤ p - r := by
  let s := p.sqrt
  have hs : 8 * r ≤ s := Nat.le_sqrt'.mpr (by calc
    (8 * r) ^ 2 = 64 * r ^ 2 := by ring
    _ ≤ _ := hp)
  have hspos : 0 < s := by omega
  have h8 : 8 * (r * s) ≤ p := by
    have h := (Nat.mul_le_mul_right s hs).trans (Nat.sqrt_le p)
    simpa only [mul_assoc, s] using h
  have hrle : r ≤ r * s := by
    simpa using Nat.mul_le_mul_left r (Nat.succ_le_of_lt hspos)
  have hrp : r < p := by omega
  have hsub : paperHasseUpper p - (p - r) = 3 + 2 * s + r := by
    change p + 3 + 2 * s - (p - r) = _
    omega
  refine ⟨hrp, ?_, ?_⟩
  · unfold paperHasseUpper
    omega
  · calc
      2 * r * (paperHasseUpper p - (p - r)) ≤ 2 * r * (3 * s) := by
        rw [hsub]
        exact Nat.mul_le_mul_left _ (by omega)
      _ = 6 * (r * s) := by ring
      _ ≤ p - r := by omega

/-- Quantities in the per-magnitude estimate are bounded uniformly over
all support lengths under the paper's bounded-density hypothesis. -/
theorem paperProfileNumericGuards (p r C j : ℕ) (hr : 5 ≤ r) (hC : C ≤ r) (hj : j ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * p) :
    paperGridSize r ≤ p ∧
      (paperHasseUpper p) ^ j ≤ 2 * p.descFactorial j ∧
      2 ^ (j + 1) * r ^ 2 ≤ paperHasseUpper p := by
  obtain ⟨_, hgrid, hlarge, hmix⟩ := paperDensityGuards p r C hr hC density
  obtain ⟨hp, hL, hsize⟩ := paperHasseGuard p r hr hlarge
  refine ⟨hgrid, pointCountFactorBound p _ r j hp hL hj hsize, ?_⟩
  calc
    2 ^ (j + 1) * r ^ 2 ≤ 2 ^ (r + 1) * r ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ p := hmix
    _ ≤ paperHasseUpper p := by unfold paperHasseUpper; omega

/-- Explicit version of the `O(r⁻³)` projection bound in the theorem.
A bounded density can be replaced by any natural upper bound `C`. -/
theorem paperProjectionTailBoundedDensity {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p r C : ℕ) (hr : 5 ≤ r) (hC : C ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * p)
    (solutions : Ω → Finset (Σ k : Fin r, GridProfile (paperGridSize r) r k))
    (perProfile : ∀ i : Σ k : Fin r, GridProfile (paperGridSize r) r k,
      uniformProbability (fun x => i ∈ solutions x) ≤ (6 / (p : ℚ)) * 2 ^ i.1.val) :
    uniformProbability (fun x => r ^ 4 ≤
      ((solutions x).biUnion (fun i => i.2.1.val)).card)
        ≤ 12 * (C : ℚ) / (r : ℚ) ^ 3 := by
  have hrp : 0 < r := by omega
  have hN : 0 < paperGridSize r := by unfold paperGridSize; positivity
  obtain ⟨hlarge, hgrid, _, _⟩ := paperDensityGuards p r C hr hC density
  have hp : (0 : ℚ) < p := by exact_mod_cast hN.trans_le hgrid
  have hratio : (paperGridSize r : ℚ) ^ r / r.factorial / p ≤ C := by
    apply (div_le_iff₀ hp).2
    apply (div_le_iff₀ (show (0 : ℚ) < r.factorial by positivity)).2
    exact_mod_cast (show paperGridSize r ^ r ≤ C * p * r.factorial by
      convert density using 1; ring)
  apply (profileProjectionTail (paperGridSize r) r hN hrp hlarge solutions p hp 6
    (by norm_num) perProfile).trans
  norm_num
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)


/-- Turn the bounded density as written in the paper into a natural-number
inequality, using an integral upper bound on that density. -/
theorem paperDensityOfRatio (p r C : ℕ) (hp : 0 < p)
    (density : (paperGridSize r : ℚ) ^ r / r.factorial / p ≤ C) :
    paperGridSize r ^ r ≤ C * r.factorial * p := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hfQ : (0 : ℚ) < r.factorial := by positivity
  have h := (div_le_iff₀ hfQ).1 ((div_le_iff₀ hpQ).1 density)
  have hn : paperGridSize r ^ r ≤ C * p * r.factorial := by exact_mod_cast h
  convert hn using 1; ring

/-- The per-profile estimate under bounded density on the smallest grid.
The point-count hypotheses are the remaining geometric inputs. -/
theorem paperProfileProbabilityInOriginalLaw {F : Type*} [Fintype F] [Nonempty F]
    {j r C : ℕ} (select : Fin j ↪ Fin (paperGridSize r)) (hr : 5 ≤ r) (hC : C ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * Fintype.card F)
    (hj : 0 < j) (hjr : j ≤ r) (m : Fin j → ℕ)
    (hpositive : ∀ i, 0 < m i) (hsum : ∑ i, m i = r)
    (E : (∀ i : Fin j, ↥(signedMagnitudes (m i))) → OrderedSample F j → Prop)
    (hgeo : ∀ a, Nat.card {x // E a x} ≤
      2 * paperHasseUpper (Fintype.card F) ^ j +
        2 ^ (j + 1) * r ^ 2 * paperHasseUpper (Fintype.card F) ^ (j - 1)) :
    uniformProbability (fun x : OrderedSample F (paperGridSize r) =>
      ∃ a, E a (restrictSample select x)) ≤
      (6 / (Fintype.card F : ℚ)) * 2 ^ (r - j) := by
  obtain ⟨hgrid, hL, hmix⟩ :=
    paperProfileNumericGuards (Fintype.card F) r C j hr hC hjr density
  exact profileProbabilityInOriginalLaw select hgrid hj m hpositive hsum E hL hmix hgeo

end SemaevLastFall
