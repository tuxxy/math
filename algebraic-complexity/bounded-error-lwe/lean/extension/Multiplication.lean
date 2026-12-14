import MixedSupport

/-! Charge only variable multiplication lines. Every linear combination,
input, and use of a previously calculated row is free. We prove a
deterministic lower bound from a distance property of the sampled cubes. -/
namespace TernaryLWE.Extension
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F]
local notation "P" => MvPolynomial σ F

inductive Paid (I : Set P) : List P → ℕ → Prop
  | start : Paid I [] 0
  | input {rows p v} (prev : Paid I rows v) (seed : p ∈ I) : Paid I (p :: rows) v
  | combine {rows p q v} (prev : Paid I rows v) (hp : p ∈ rows) (hq : q ∈ rows)
      (a b : F) : Paid I ((a • p + b • q) :: rows) v
  | multiply {rows p v} (prev : Paid I rows v) (hp : p ∈ rows) (i : σ) :
      Paid I ((X i * p) :: rows) ((X i * p).support.card + v)

theorem bill {I : Set P} {rows : List P} (valid : Script I rows) :
    ∃ v, Paid I rows v ∧ v ≤ size rows := by
  induction valid with
  | start => exact ⟨0,.start,le_rfl⟩
  | input _ seed ih =>
    obtain ⟨v,hv,le⟩ := ih
    exact ⟨v,.input hv seed,le.trans (Nat.le_add_left _ _)⟩
  | combine _ hp hq a b ih =>
    obtain ⟨v,hv,le⟩ := ih
    exact ⟨v,.combine hv hp hq a b,le.trans (Nat.le_add_left _ _)⟩
  | multiply _ hp i ih =>
    obtain ⟨v,hv,le⟩ := ih
    exact ⟨_,.multiply hv hp i,Nat.add_le_add_left le _⟩

variable [Fintype σ] [Fintype ι] [DecidableEq σ]

def triples (A : ι → σ → F) (c : ι → F) (S : Finset σ) :=
  Finset.univ.filter (fun T : Finset σ =>
    ∃ i j k, i ∉ S ∧ j ∉ S ∧ k ∉ S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      T = {i,j,k} ∧ entry A c i j k ≠ 0)

/-- Every nonzero linear combination of cubes retains w distinct
squarefree triples after fixing fewer than r variables. -/
def Distance (A : ι → σ → F) (r w : ℕ) :=
  ∀ c : ι → F, c ≠ 0 → ∀ S : Finset σ, S.card < r → w ≤ (triples A c S).card

variable {A : ι → σ → F} {b : ι → F} {S : Finset σ} {x : σ → F}
    {p : MvPolynomial σ F} {c : ι → F} {r w : ℕ}

theorem triple_count (six : (6:F) ≠ 0) (rep : traceEq A b S x p c) :
    (triples A c S).card ≤ p.support.card := by
  refine (Finset.card_le_card (t := p.support.image (fun d => d.support \ S)) ?_).trans
    Finset.card_image_le
  intro T h
  obtain ⟨i,j,k,hi,hj,hk,_,_,_,rfl,ne⟩ := (Finset.mem_filter.mp h).2
  apply support_test p i j k S x hi hj hk
  rw [trace_test A b S x p c rep hi hj hk]
  exact mul_ne_zero six ne

theorem cheap_zero (six : (6:F) ≠ 0) (rep : traceEq A b S x p c)
    (dist : Distance A r w) (pos : 0 < w) (hs : S.card < r)
    (hp : p.totalDegree ≤ 2) : eval x p = 0 := by
  by_cases z : c = 0
  · simpa [z] using rep x (fun _ _ => rfl)
  obtain ⟨T,hT⟩ := Finset.card_pos.mp (pos.trans_le (dist c z S hs))
  obtain ⟨i,j,k,hi,hj,hk,_,_,_,_,ne⟩ := (Finset.mem_filter.mp hT).2
  have eq := trace_test A b S x p c rep hi hj hk
  rw [test_low _ hp,Pi.zero_apply] at eq
  exact False.elim (mul_ne_zero six ne eq.symm)

omit [DecidableEq σ] in
lemma trace_down {T : Finset σ} (rep : traceEq A b S x p c) (sub : S ⊆ T) :
    traceEq A b T x p c := fun y hy => rep y (fun j hj => hy j (sub hj))

variable [Fintype F] [DecidableEq ι]

theorem keep_trace (six : (6:F) ≠ 0) (dist : Distance A r w) (x : σ → F)
    {rows : List P} {v : ℕ} (h : Paid (system A b) rows v) (small : v < r*w) :
    ∃ S : Finset σ, S.card * w ≤ v ∧ ∀ p ∈ rows, ∃ c, traceEq A b S x p c := by
  induction h with
  | start => exact ⟨∅,by simp,by simp⟩
  | input _ seed ih =>
    obtain ⟨S,hs,tr⟩ := ih small
    refine ⟨S,hs,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · rcases seed with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact ⟨unitRow i, fun y _ => by simp [unitRow,Pi.single_apply,ite_mul]⟩
      · refine ⟨0,fun y _ => ?_⟩
        rw [values_at,eval_gridEquation_eq_zero _ _ _ (Finset.mem_univ _)]
        simp
    exact tr p hp
  | @combine rows p q v _ hp hq a d ih =>
    obtain ⟨S,hs,tr⟩ := ih small
    obtain ⟨c,hc⟩ := tr p hp
    obtain ⟨e,he⟩ := tr q hq
    refine ⟨S,hs,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · refine ⟨a • c + d • e, fun y hy => ?_⟩
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc y hy,he y hy,
        Finset.mul_sum,add_mul,mul_assoc,Finset.sum_add_distrib]
    exact tr z hz
  | @multiply rows p v _ hp i ih =>
    obtain ⟨S,hs,tr⟩ := ih (by omega)
    obtain ⟨c,hc⟩ := tr p hp
    by_cases zero : c = 0
    · refine ⟨S,hs.trans (Nat.le_add_left _ _),?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · refine ⟨0,fun y hy => ?_⟩
        rw [map_mul,Pi.mul_apply,hc y hy]
        simp [zero]
      exact tr z hz
    have low : S.card < r := lt_of_mul_lt_mul_right (hs.trans_lt (by omega : v < r*w))
      (Nat.zero_le _)
    have cost : w ≤ (X i * p).support.card := by
      rw [support_X_mul,Finset.card_map]
      exact (dist c zero S low).trans (triple_count six hc)
    refine ⟨insert i S,?_,?_⟩
    · apply (Nat.mul_le_mul_right w (Finset.card_insert_le i S)).trans
      rw [add_mul,one_mul,add_comm]
      exact Nat.add_le_add cost hs
    have sub := Finset.subset_insert i S
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · refine ⟨x i • c,fun y hy => ?_⟩
      rw [map_mul,Pi.mul_apply,trace_down hc sub y hy,values_at,eval_X,hy i (by simp)]
      simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]
    obtain ⟨e,he⟩ := tr z hz
    exact ⟨e,trace_down he sub⟩

/-- Each expensive product pays for one more fixed variable. If fewer
than r are fixed, a target nonzero at the chosen point cannot be present. -/
theorem multiplication_cost [DecidableEq F] (three : (ternary F).card = 3)
    (six : (6:F) ≠ 0) (dist : Distance A r w) {rows : List P} {v : ℕ}
    (h : Paid (system A b) rows v) (appears : p ∈ rows)
    (nz : p ≠ 0) (low : p.totalDegree ≤ 2) : r*w ≤ v := by
  by_contra! small
  have pos : 0 < w := Nat.pos_of_ne_zero (fun e => by simp [e] at small)
  apply nz
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => ternary F)
  · intro j
    exact (degreeOf_le_totalDegree _ _).trans_lt (by omega)
  intro x _
  obtain ⟨S,hs,tr⟩ := keep_trace six dist x h small
  obtain ⟨c,rep⟩ := tr p appears
  exact cheap_zero six rep dist pos (lt_of_mul_lt_mul_right (hs.trans_lt small)
    (Nat.zero_le _)) low

end
end TernaryLWE.Extension
