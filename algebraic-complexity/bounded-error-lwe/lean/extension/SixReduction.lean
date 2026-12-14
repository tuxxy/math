import SixEquation

/-! No quantifier over adaptive marks in the new third-order event.
All the sums are evaluated on the original, unpunctured matrix. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

open Filter

def totalSix (A : ι → σ → F) (c : Table σ ι F) (W : Finset σ) :=
  ∑ T ∈ W.powersetCard 3, pairing (fun _ => True) A c T (W \ T)

def exceptions (A : ι → σ → F) (c : Table σ ι F) :=
  (Finset.univ.powersetCard 6).filter (fun W => totalSix A c W ≠ 0)

def splitSets (A : ι → σ → F) (c : Table σ ι F) :=
  (visible (fun _ => True) A c).filter (fun W => totalSix A c W = 0)

theorem split_twice (two : (2:F) ≠ 0) {W : Finset σ} {c : Table σ ι F}
    (mem : W ∈ splitSets A c) :
    ∃ T ∈ W.powersetCard 3, ∃ U ∈ W.powersetCard 3,
      U ≠ T ∧ U ≠ W \ T ∧ pairing (fun _ => True) A c T (W \ T) ≠ 0 ∧
        pairing (fun _ => True) A c U (W \ U) ≠ 0 :=
  two_splits two (Finset.mem_filter.mp mem).2 (Finset.mem_filter.mp mem).1

lemma full_test (all : ∀ W, W.card = 3 → L W) :
    test (fun _ => True) A = test L A := by
  apply LinearMap.ext
  intro v
  funext T
  have eq (h : ι) : row (fun _ => True) A T h = row L A T h := by
    by_cases len : T.card = 3
    · simp [row,all _ len,len]
    simp [row,len]
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,eq]

theorem unmarked {c : Table σ ι F} (th : Thick L s B) (all : ∀ W, W.card = 3 → L W)
    (layer : ∀ T, c T ≠ 0 → L T ∧ T.card = 3)
    (z : ∀ U, L U → U.card = 6 → alt U (render A 0 1 c) = 0) :
    exceptions A c ⊆ missing L ∧ visible L A c ⊆ splitSets A c := by
  have tr (U) (hu : L U) (le : U.card = 6) : totalSix A c U = 0 := by
    have e := six_equation (A:=A) th le hu layer
    rw [z U hu le,mul_zero] at e
    simpa only [totalSix,pairing,full_test all] using e
  constructor
  · intro U hu
    obtain ⟨le,miss⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨le,fun h => miss (tr U h (Finset.mem_powersetCard.mp le).2)⟩
  intro U hu
  obtain ⟨le,T,V,⟨_,ct,_,cv,dis,live⟩,rfl,nz⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨le,T,V,⟨trivial,ct,trivial,cv,dis,trivial⟩,
    rfl,?_⟩,tr _ live (Finset.mem_powersetCard.mp le).2⟩
  simpa only [pairing,full_test all] using nz

variable {n m q k p : ℕ} [Fact (Nat.Prime q)]

def Imbalance (C : ℕ) (A : Fin m → Fin n → ZMod q) :=
  ∃ c : Table (Fin n) (Fin m) (ZMod q),
    (∀ T, c T ≠ 0 → T.card = 3) ∧ (exceptions A c).card ≤ C*n^2 ∧
      n^3 ≤ 131072000*(splitSets A c).card

theorem imbalance_of_extra {A : Fin m → Fin n → ZMod q}
    {H : Family (Fin n)} (hk : 2 ≤ k) (pad : k+1 ≤ p) (hm : H.card ≤ n^k)
    (all : ∀ W ∈ H, W.card = p+3) (pos : 0 < radius n p)
    (lg : n^p < radius n p ^ (p+1))
    (room : 3*margin n p*n^2 < ((n/4)^3+1023)/1024)
    (hq : 25 ≤ q) (good : twoBlocks A) (tensor : TensorGood A) (hn : 32 ≤ n)
    (large : 131072000*sixCost k p ≤ n)
    (bad : Extra (survives H (p+3) (radius n p)) A 3) :
    Imbalance (sixCost k p) A := by
  have six : (6 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 6).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  have two : (2 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 2).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  obtain ⟨c,layer,z,spread⟩ := many_six hk pad hm all pos lg room six two good tensor hn large bad
  have th := thick_survives all pos (by
    rw [show p+3-2=p+1 by omega]
    exact (hm.trans (Nat.pow_le_pow_right (by omega : 0 < n) (by omega : k ≤ p))).trans_lt lg)
  obtain ⟨small,big⟩ := unmarked th (triple_live pad hm pos lg) layer z
  exact ⟨c,fun T ne => (layer T ne).2,(Finset.card_le_card small).trans
    (missing_bound hk pad hm all pos),spread.trans (Nat.mul_le_mul_left _ (Finset.card_le_card big))⟩

def FourthUp (k : ℕ) (A : Fin m → Fin n → ZMod q) :=
  ∃ H : Family (Fin n), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = (k+1)+3) ∧
    ∃ j, 4 ≤ j ∧ j ≤ k+1 ∧ Extra (survives H ((k+1)+3) (radius n (k+1))) A j

theorem gap_six {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 2 ≤ k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (First.ProductProof (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) +
        n^a * count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) =>
          Imbalance (sixCost k (k+1)) A ∨ FourthUp k A) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  filter_upwards [gap_homogeneous hκ q law (by omega : 0 < k) (a+1),
    tensor_law hκ q gapSamples law gap_law (a+1),blocks_law hκ q gapSamples law gap_law (a+1),
    room_law (k+1),modulus_sizes hκ hH law,eventually_ge_atTop 32,
    eventually_ge_atTop (131072000*sixCost k (k+1))] with n est tensor blocks room field hn large
  obtain ⟨rp,lg,_,rd⟩ := room
  have split : count (HigherExtra (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
      count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) => ¬TensorGood A) +
      count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) => ¬twoBlocks A) +
      count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) =>
        Imbalance (sixCost k (k+1)) A ∨ FourthUp k A) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases ok : TensorGood A
    · by_cases good : twoBlocks A
      · by_cases bad : HigherExtra k A
        · have e : Imbalance (sixCost k (k+1)) A ∨ FourthUp k A := by
            obtain ⟨M,hm,all,j,lo,hi,h⟩ := bad
            by_cases eq : j = 3
            · subst j
              exact Or.inl (imbalance_of_extra hk le_rfl hm all rp lg rd field.1 good ok hn large h)
            exact Or.inr ⟨M,hm,all,j,by omega,hi,h⟩
          rw [ite_eq_left e]; split_ifs; omega
        simp [bad]
      simp [good]; split_ifs <;> omega
    simp [ok]; split_ifs <;> omega
  have z := Nat.mul_le_mul_left (n^(a+1)) split
  rw [mul_add,mul_add] at z
  have big := est.trans (Nat.add_le_add_left (z.trans
    (Nat.add_le_add_right (Nat.add_le_add tensor blocks) _)) _)
  rw [pow_succ,mul_comm (n^a),mul_assoc,mul_assoc,← add_assoc] at big
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  rw [mul_add n]
  exact big.trans (Nat.add_le_add_right
    ((show ∀ x : ℕ, x+(x+x) = 3*x by intro x; ring) _ |>.le.trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ n))) _)

end
end TernaryLWE.Extension.Homogeneous
