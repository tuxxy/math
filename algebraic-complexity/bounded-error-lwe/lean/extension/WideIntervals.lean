import WideLaw

/-! Bounded integer errors, interpreted modulo the prime. All
alphabets may vary from row to row within one common interval.
Secret sets may be ternary, unrestricted, or any intermediate sets. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype σ] [Fintype τ]


variable [DecidableEq F] {B : ℕ}

def alphabet (F : Type) [Field F] [DecidableEq F] (B : ℕ) :=
  (Finset.Icc (-(B:ℤ)) (B:ℤ)).image (fun z : ℤ => (z:F))

theorem has_ternary (pos : 1 ≤ B) : ternary F ⊆ alphabet F B := by
  intro u hu
  simp only [ternary,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact Finset.mem_image.mpr ⟨0,Finset.mem_Icc.mpr (by omega),by simp⟩
  · exact Finset.mem_image.mpr ⟨1,Finset.mem_Icc.mpr (by omega),by simp⟩
  exact Finset.mem_image.mpr ⟨-1,Finset.mem_Icc.mpr (by omega),by simp⟩

theorem differences_card (F : Type) [Field F] [DecidableEq F] (B : ℕ) :
    (alphabet F (2*B)).card ≤ 4*B+1 := by
  unfold alphabet
  apply Finset.card_image_le.trans
  rw [Int.card_Icc]
  omega

theorem interval_within {E : ι → Finset F} (limit : ∀ i, E i ⊆ alphabet F B) :
    Within (alphabet F (2*B)) E := by
  intro i u hu v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (limit i hu)
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (limit i hv)
  rw [Finset.mem_Icc] at hx hy
  exact Finset.mem_image.mpr ⟨x-y,Finset.mem_Icc.mpr (by omega),by simp⟩

variable {q n m D : ℕ} [Fact (Nat.Prime q)]

def Bounded (B D : ℕ) (A : Fin m → Fin n → ZMod q) : Prop :=
  Guarantees A D ∧
  ∀ (E : Fin m → Finset (ZMod q)) (S : Fin n → Finset (ZMod q)),
    (∀ i, ternary (ZMod q) ⊆ E i) → (∀ j, ternary (ZMod q) ⊆ S j) →
    (∀ i, E i ⊆ alphabet (ZMod q) B) →
    (∀ b, (∀ x, ¬Allowed A b E S x) → HardTarget (system A b E S) D 1) ∧
    ∀ (s : Fin n → ZMod q) (e : Fin m → ZMod q),
      (∀ j, s j ∈ S j) → (∀ i, e i ∈ E i) →
      let b := offsets A s e
      Allowed A b E S s ∧ (∀ x, Allowed A b E S x → x = s) ∧
        ∀ j, HardTarget (system A b E S) D (X j - C (s j))

theorem of_joint {A : Fin m → Fin n → ZMod q}
    (event : Joint (alphabet (ZMod q) (2*B)) D A) : Bounded B D A := by
  refine ⟨event.1,?_⟩
  intro E S he hs limit
  exact ⟨fun b => inconsistent event.1 b he hs,
    planted event.1 event.2 he hs (interval_within limit)⟩

open Filter

theorem bounded_errors (κ : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))],
      ModulusLaw κ q → SampleLaw m →
      let D := fun n => cutoff c n (m n)
      Tendsto D atTop atTop ∧ ∀ r : ℕ, 0 < r → ∀ a : ℕ,
      ∀ᶠ n in atTop, ∀ B : ℕ, 1 ≤ B → (4*B+1)^r ≤ q n ^ (r-1) →
        n^a * count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬Bounded B (D n) A) ≤
          Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨c,hc,law⟩ := joint_asymptotic κ hκ
  refine ⟨c,hc,?_⟩
  intro q m inst hq hm D
  obtain ⟨grows,est⟩ := law q m hq hm
  refine ⟨grows,?_⟩
  intro r hr a
  filter_upwards [est r hr a] with n pay
  intro B _ fit
  apply le_trans _ (pay (alphabet (ZMod (q n)) (2*B))
    ((Nat.pow_le_pow_left (differences_card _ _) r).trans fit))
  apply Nat.mul_le_mul_left
  rw [count_eq,count_eq]
  exact Nat.card_le_card_of_injective (fun a =>
    ⟨a.val,fun j => a.property (of_joint j)⟩) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

theorem fixed_errors (κ : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))],
      ModulusLaw κ q → SampleLaw m → ∀ B : ℕ, 1 ≤ B → ∀ a : ℕ,
      ∀ᶠ n in atTop,
        n^a * count (fun A : Fin (m n) → Fin n → ZMod (q n) =>
          ¬Bounded B (cutoff c n (m n)) A) ≤
          Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨c,hc,law⟩ := bounded_errors κ hκ
  refine ⟨c,hc,?_⟩
  intro q m inst hq hm B pos a
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  have hh : H ≠ 0 := by
    have h : (0:ℝ) < H := lt_trans (by positivity) hH
    exact_mod_cast h.ne'
  filter_upwards [(law q m hq hm).2 2 (by decide) a,modulus_sizes hκ hH hq,
    eventually_ge_atTop (((4*B+1)^2)^H)] with n pay big hn
  apply pay B pos
  rw [show 2-1=1 by decide,pow_one]
  exact (Nat.pow_le_pow_iff_left hh).mp
    (hn.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) n).trans big.2))

end
end TernaryLWE.Extension.Wide
