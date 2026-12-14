import WideMasks

/-! Degree and proof-size bounds for variable error and secret sets.
All offsets and choices of these sets are inside the matrix event. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype σ] [Fintype τ]

open Ext Filter
variable {q n m H D : ℕ}

def WideFailure (q : ℕ) [Fact (Nat.Prime q)] (n m D a : ℕ) :=
  n^a * count (fun A : Fin m → Fin n → ZMod q => ¬Guarantees A D) ≤
    Fintype.card (Fin m → Fin n → ZMod q)

theorem wide_growing [Fact (Nat.Prime q)] (hn : 64 ≤ n) (hd : 5 ≤ D)
    (hh : H ≠ 0) (hq : 25 ≤ q) (lab : n^4 ≤ q^H) (_large : 4*n ≤ m)
    (small : m+n ≤ n^3) (scale : Scale n m D H) :
    WideFailure q n m D D := by
  let inst : CharP (ZMod q) (Fintype.card (ZMod q)) := by rw [ZMod.card]; infer_instance
  have cap := scale_cap hn hd hh scale
  have dn := (Nat.le_mul_of_pos_left D (Nat.pos_of_ne_zero hh)).trans cap
  have labels := small.trans ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)).trans lab)
  have fits := fits_of_scale hn hh hd labels scale
  have prime := Fact.out (p := Nat.Prime q)
  obtain ⟨t,ht⟩ : ∃ t, q = 2*t+3 := by
    obtain ⟨u,hu⟩ := prime.odd_of_ne_two (by omega)
    exact ⟨u-1,by omega⟩
  let u := cost q n (m+n) D + 2
  let v := q^(2*H*D)
  have estimate := wide_count (ι:=Fin m) (σ:=Fin n) (three_errors (q:=q) (by omega))
    (by simpa using hn) D t u v (by rw [ZMod.card]; exact ht) hd (by simp; omega)
    (fun τ _ _ lo hi => uniform_rank q ht fits (by simpa using lo) (by simpa using hi)
      (by rw [Fintype.card_sum,Fintype.card_fin]; simp only [Fintype.card_fin] at hi; omega))
  have bound : n^D * (34*u) ≤ v := by
    have pay := rank_error hn hd hh hq lab small dn
    apply le_trans _ pay
    change n^D*(34*u) ≤ 2*n^D*(33*u)
    have le := Nat.mul_le_mul_left (n^D*u) (by decide : 34 ≤ 2*33)
    convert le using 1 <;> ring
  unfold WideFailure
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v by unfold v; positivity)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ estimate).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ bound)

theorem wide_asymptotic (κ : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))],
      ModulusLaw κ q → SampleLaw m →
      let D := fun n => cutoff c n (m n)
      Tendsto D atTop atTop ∧
      (∀ᶠ n in atTop, WideFailure (q n) n (m n) (D n) (D n)) ∧
      (∀ a : ℕ, ∀ᶠ n in atTop, WideFailure (q n) n (m n) (D n) a) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  have hh : H ≠ 0 := by
    have h : (0 : ℝ) < H := lt_trans (by positivity) hH
    exact_mod_cast h.ne'
  refine ⟨constant H,constant_pos hh,?_⟩
  intro q m _ hq hm D
  have grows : Tendsto D atTop atTop := cutoff_grows hh hm
  have strong : ∀ᶠ n in atTop, WideFailure (q n) n (m n) (D n) (D n) := by
    filter_upwards [modulus_sizes hκ hH hq,sample_sizes hm,
      eventually_ge_atTop 64,grows.eventually (eventually_ge_atTop 5)] with n qlaw samples hn hd
    exact wide_growing hn hd hh qlaw.1 qlaw.2 samples.1 samples.2
      (cutoff_scale hn (by have := samples.1; omega) hh)
  refine ⟨grows,strong,fun a => ?_⟩
  filter_upwards [strong,grows.eventually (eventually_ge_atTop a),eventually_ge_atTop 1]
    with n bound ha hn
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn ha)).trans bound


def PolyWide (k : ℕ) [Fact (Nat.Prime q)] (A : Fin m → Fin n → ZMod q) : Prop :=
  ∃ (b : Fin m → ZMod q) (E : Fin m → Finset (ZMod q)) (S : Fin n → Finset (ZMod q)),
    (∀ i, ternary (ZMod q) ⊆ E i) ∧ (∀ j, ternary (ZMod q) ⊆ S j) ∧
    ∃ rows p, Script (system A b E S) rows ∧ p ∈ rows ∧ p ≠ 0 ∧
      p.totalDegree ≤ 2 ∧ size rows ≤ n^k

theorem wide_no_polynomial_size {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (hm : SampleLaw m) (gap : BelowLogGap m) (k a : ℕ) :
    ∀ᶠ n in atTop, n^a * count (PolyWide (m:=m n) (n:=n) (q:=q n) k) ≤
      Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨c,hc,thm⟩ := wide_asymptotic κ hκ
  obtain ⟨_,_,fail⟩ := thm q m law hm
  filter_upwards [fail a,size_scale hm gap hc k] with n bound high
  apply le_trans _ bound
  apply Nat.mul_le_mul_left
  rw [count_eq,count_eq]
  let D := cutoff c n (m n)
  have sub (A : Fin (m n) → Fin n → ZMod (q n)) (h : PolyWide k A) : ¬Guarantees A D := by
    intro good
    obtain ⟨b,E,S,he,hs,ys,p,v,mem,nz,low,small⟩ := h
    exact (not_le_of_gt high) ((good.expanded b E S he hs _ _ v mem nz low).2.trans small)
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val,sub x.val x.property⟩)
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

end
end TernaryLWE.Extension.Wide
