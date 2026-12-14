import Star

/-! The first-order estimate also excludes isolated collections with a
common core at any order, if their unavailable four-coordinate tests
can be covered by linearly many small sets. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

open Filter

variable {n m q C : ℕ} [Fact (Nat.Prime q)]

def Covered (C : ℕ) (L : Finset (Fin n) → Prop) (R S : Finset (Fin n)) :=
  ∃ D : Family (Fin n), D.card ≤ C*n ∧ (∀ W ∈ D, 2 ≤ W.card ∧ W.card ≤ 4) ∧
    ∀ I ⊆ S, I.card = 4 → ¬L (R ∪ I) → ∃ W ∈ D, W ⊆ I

def BadStar (C : ℕ) (A : Fin m → Fin n → ZMod q) :=
  ∃ L y, ∃ x : Fin n → ZMod q, ∃ j c, (∀ i, x i ≠ 0) ∧ Fall L A y x j c ∧
    ∃ R S : Finset (Fin n), R.card+1 = j ∧ Star c R S ∧ n/8 ≤ S.card ∧ Covered C L R S

lemma star_cost (C : ℕ) : 3*shrink (3*C) ≤ shrink (holeCost (9*C+4)) := by
  let k := 9*C+4
  have sm : k+3 ≤ holeCost k := by
    have hm : 0 < (2*loss k)^(k-1) := by unfold loss; positivity
    exact (Nat.lt_two_pow_self (n:=k+3)).le.trans (Nat.le_mul_of_pos_right _ hm)
  unfold k at sm
  unfold shrink penalty
  omega

lemma to_active {A : Fin m → Fin n → ZMod q} (hq : 25 ≤ q) (hn : 32 ≤ n)
    (bad : BadStar C A) (b : ℕ) :
    LargeActive b (n/(shrink (holeCost (9*C+4))*b)) A := by
  obtain ⟨L,y,x,j,c,nz,fall,R,S,order,star,many,D,cost,limits,kill⟩ := bad
  have le : D.card ≤ (3*C)*(n/2) := cost.trans (by
    rw [mul_comm 3,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega))
  obtain ⟨T,sub,bd,clean⟩ := clean_subset limits le (by omega : n/2/4 ≤ S.card) (by omega)
  have size : n ≤ shrink (holeCost (9*C+4))*T.card := by
    apply (show n ≤ 3*(n/2) by omega).trans
    apply (Nat.mul_le_mul_left 3 bd).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (star_cost C)
  have six : (6 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 6).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  refine ⟨T,?_,star_active fall six nz order ?_ ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < shrink (holeCost (9*C+4)) by
      unfold shrink; positivity)
    rw [← mul_assoc,mul_right_comm]
    exact (Nat.mul_div_le _ _).trans size
  · exact ⟨Disjoint.mono_right sub star.disjoint,fun i hi => star.active i (sub hi),
      fun V hv => star.isolated V (hv.trans (Finset.union_subset_union_right sub))⟩
  intro I hi len
  by_contra miss
  obtain ⟨W,hw,inc⟩ := kill I (hi.trans sub) len miss
  exact clean W hw (inc.trans hi)

theorem star_rare {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) (C a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (BadStar (m:=m n) (n:=n) (q:=q n) C) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  obtain ⟨b,_,_,rfl,act⟩ := active_law hκ q m law samples (9*C+4) a
  filter_upwards [act,modulus_sizes hκ hH law,eventually_ge_atTop 32] with n est field hn
  exact (Nat.mul_le_mul_left _
    (count_le (fun _ bad => to_active field.1 hn bad b))).trans est

end
end TernaryLWE.Extension.First
