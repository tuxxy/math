import TernaryLWEUpper

/-!
# Polynomial size and the logarithmic gap

The size conclusion at the ninth-root scale rules out every fixed
polynomial size below n³/log⁹ n. The last theorem exhibits a limitation
of the support-deletion argument, independently of any polynomial system.
-/
namespace TernaryLWE
open MvPolynomial Filter Topology
open scoped Classical
noncomputable section

def BelowLogGap (m : ℕ → ℕ) :=
  Tendsto (fun n : ℕ => (m n : ℝ) * (Real.log n)^9 / (n:ℝ)^3) atTop (𝓝 0)

/-- Every fixed polynomial fits strictly below the monomial count eventually. -/
theorem size_scale {m : ℕ → ℕ} (hm : SampleLaw m) (gap : BelowLogGap m)
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ᶠ n in atTop, n^k < 2 ^ ((cutoff c n (m n)+1)/2-3) := by
  let L : ℕ := 2*k+8
  let R : ℝ := 4*(L:ℝ)/c
  have lp : 0 < L := by unfold L; omega
  have rp : 0 < R := by unfold R; positivity
  filter_upwards [sample_sizes hm,eventually_ge_atTop 64,
    gap.eventually_lt_const (show 0 < 1 / R^9 by positivity)] with n samples hn hi
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have mp : 0 < (m n : ℝ) := by
    exact_mod_cast (show 0 < m n by have := samples.1; omega)
  have lg : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have ineq : R*Real.log n ≤ root 9 ((n:ℝ)^3) (m n) := by
    unfold root
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 9 ≠ 0),
      Real.rpow_inv_natCast_pow (by positivity) (by decide : 9 ≠ 0)]
    rw [le_div_iff₀ mp]
    have h := (div_lt_div_iff₀ (pow_pos np 3) (pow_pos rp 9)).mp hi
    rw [mul_pow]
    convert h.le using 1 <;> ring
  have bound : L * bits n ≤ cutoff c n (m n) := by
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ (L:ℝ)*(4*Real.log n) := by gcongr; exact log_bits hn
      _ = c * (R*Real.log n) := by unfold R; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_max_of_le_right (le_max_of_le_left ineq)) hc.le
  have lg2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h : bits n * k < (cutoff c n (m n)+1)/2-3 := by
    have pos : 0 < bits n := Nat.succ_pos _
    rw [show L * bits n = 2*(bits n * k)+8*bits n by unfold L; ring] at bound
    omega
  apply lt_of_le_of_lt (Nat.pow_le_pow_left lg2.le k)
  rw [← pow_mul]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr h

/-- Event expressed directly in terms of actual explicit scripts. -/
def PolyProof {m n q : ℕ} [Fact (Nat.Prime q)] (k : ℕ)
    (A : Fin m → Fin n → ZMod q) : Prop :=
  ∃ b rows p, Script (system A b) rows ∧ p ∈ rows ∧ p ≠ 0 ∧
    p.totalDegree ≤ 2 ∧ size rows ≤ n^k

theorem no_polynomial_size {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (hm : SampleLaw m) (gap : BelowLogGap m) (k a : ℕ) :
    ∀ᶠ n in atTop, n^a * count (PolyProof (m:=m n) (n:=n) (q:=q n) k) ≤
      Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨c,hc,thm⟩ := asymptotic_bounds κ hκ
  obtain ⟨_,_,fail⟩ := thm q m law hm
  filter_upwards [fail a,size_scale hm gap hc k] with n bound high
  apply le_trans _ bound
  apply Nat.mul_le_mul_left
  rw [count_eq,count_eq]
  let D := cutoff c n (m n)
  have sub (A : Fin (m n) → Fin n → ZMod (q n)) (h : PolyProof k A) : ¬Bounds A D := by
    intro good
    obtain ⟨b,ys,p,v,mem,nz,low,small⟩ := h
    exact (not_le_of_gt high) ((good.script b v mem nz low).2.trans small)
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val,sub x.val x.property⟩)
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))


/-- A small set of possible supports can defeat every deletion mask retaining
a quarter of the coordinates. This is purely a set system, with no claim
that these supports occur in a successful proof. -/
theorem mask_obstruction {n s : ℕ} (hs : 0 < s) (room : 16*s ≤ n) :
    ∃ B : Finset (Finset (Fin n)), B.card ≤ n*2^(8*s) ∧
      (∀ U ∈ B, U.card = s) ∧
      ∀ T : Finset (Fin n), n/4 ≤ T.card → ∃ U ∈ B, U ⊆ T := by
  let w := 8*s
  let t := n / w + 1
  let color := fun i : Fin n => i.val / w
  let block := fun j => Finset.univ.filter (fun i : Fin n => color i = j)
  have wp : 0 < w := by unfold w; omega
  have fit (i : Fin n) : color i ∈ Finset.range t := by
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right i.isLt.le))
  have small (j : ℕ) : (block j).card ≤ w := by
    rw [← Finset.card_range w]
    apply Finset.card_le_card_of_injOn (fun i : Fin n => i.val % w)
    · exact fun i _ => Finset.mem_range.mpr (Nat.mod_lt i.val wp)
    intro a ha b hb eq
    have same : a.val / w = b.val / w :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    change a.val % w = b.val % w at eq
    apply Fin.ext
    have h := Nat.div_add_mod a.val w
    rw [eq,same,Nat.div_add_mod] at h
    exact h.symm
  have count : t*s ≤ n/4 := by
    have h := Nat.mul_div_le n w
    rw [show w*(n/w) = 8*((n/w)*s) by unfold w; ring] at h
    unfold t
    rw [Nat.add_mul,one_mul]
    omega
  have tn : t ≤ n := (Nat.le_mul_of_pos_right _ hs).trans (count.trans (by omega))
  let B := (Finset.range t).biUnion fun j => (block j).powersetCard s
  refine ⟨B,?_,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    have h (j : ℕ) : ((block j).powersetCard s).card ≤ 2^w := by
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (small j))
    apply le_trans (Finset.sum_le_sum (s := Finset.range t) fun j _ => h j)
    simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using Nat.mul_le_mul_right (2^w) tn
  · intro U hU
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hU
    exact (Finset.mem_powersetCard.mp hj).2
  intro T hT
  have big : ∃ j ∈ Finset.range t, s ≤ (T.filter fun i => color i = j).card := by
    by_contra! h
    have strict := Finset.sum_lt_sum_of_nonempty
      (show (Finset.range t).Nonempty from ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩) h
    rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem (fun i _ => fit i),
      Finset.sum_const,Finset.card_range,smul_eq_mul] at strict
    omega
  obtain ⟨j,hj,bigj⟩ := big
  obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq bigj
  refine ⟨U,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_powersetCard.mpr ⟨?_,card⟩⟩,
    sub.trans (Finset.filter_subset _ _)⟩
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (sub hi)).2⟩

theorem mask_obstruction_log {n s c : ℕ} (hs : 0 < s) (room : 16*s ≤ n)
    (log : s ≤ c * Nat.log 2 n) :
    ∃ B : Finset (Finset (Fin n)), B.card ≤ n^(8*c+1) ∧
      (∀ U ∈ B, U.card = s) ∧
      ∀ T : Finset (Fin n), n/4 ≤ T.card → ∃ U ∈ B, U ⊆ T := by
  obtain ⟨B,h,rest⟩ := mask_obstruction hs room
  refine ⟨B,h.trans ?_,rest⟩
  rw [pow_succ,mul_comm (n^(8*c))]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 2^(Nat.log 2 n*(8*c)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ = (2^Nat.log 2 n)^(8*c) := pow_mul .. 
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

end
end TernaryLWE

