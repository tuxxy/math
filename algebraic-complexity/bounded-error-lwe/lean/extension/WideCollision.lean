import WideBounds

/-! A separate, preselected envelope W for the differences of allowed
errors ensures uniqueness on every planted instance. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype σ] [Fintype τ]


def CollisionWide (W : Finset F) (A : ι → σ → F) : Prop :=
  ∃ w : σ → F, w ≠ 0 ∧ ∀ i, response A w i ∈ W

def Allowed (A : ι → σ → F) (b : ι → F) (E : ι → Finset F) (S : σ → Finset F)
    (x : σ → F) : Prop :=
  (∀ i, b i - response A x i ∈ E i) ∧ ∀ j, x j ∈ S j

def Within (W : Finset F) (E : ι → Finset F) : Prop :=
  ∀ i, ∀ u ∈ E i, ∀ v ∈ E i, u - v ∈ W

lemma planted_allowed {E : ι → Finset F} {S : σ → Finset F} (A : ι → σ → F)
    {secret : σ → F} {err : ι → F} (sec : ∀ j, secret j ∈ S j) (noise : ∀ i, err i ∈ E i) :
    Allowed A (offsets A secret err) E S secret :=
  ⟨fun i => by simpa [offsets] using noise i,sec⟩

theorem unique_wide {A : ι → σ → F} {W : Finset F} (good : ¬CollisionWide W A)
    {b : ι → F} {E : ι → Finset F} {S : σ → Finset F} (ok : Within W E)
    {x y : σ → F} (hx : Allowed A b E S x) (hy : Allowed A b E S y) : x = y := by
  by_contra ne
  apply good
  refine ⟨x-y,sub_ne_zero.mpr ne,fun i => ?_⟩
  have eq : response A (x-y) i = (b i - response A y i) - (b i - response A x i) := by
    simp only [response,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    ring
  exact eq.symm ▸ ok i _ (hy.1 i) _ (hx.1 i)

variable [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq σ]

theorem collision_count (W : Finset F) :
    count (CollisionWide (ι := ι) (σ := σ) W) * Fintype.card F ^ Fintype.card ι ≤
      (Fintype.card F ^ Fintype.card σ - 1) *
      (Fintype.card (ι → σ → F) * W.card ^ Fintype.card ι) := by
  let Bad := {A : ι → σ → F // CollisionWide W A}
  let Vec := {w : σ → F // w ≠ 0}
  choose w hw hgood using fun A : Bad => A.property
  have right (v : Vec) : ∃ j, v.val j ≠ 0 := Function.ne_iff.mp v.property
  choose j hj using right
  let lift : Vec → (ι → F) → ι → σ → F := fun (v : Vec) (z : ι → F) (i : ι) => Pi.single (j v) (z i / v.val (j v))
  have shift (v : Vec) (A : ι → σ → F) (z : ι → F) :
      response (A + lift v z) v.val = response A v.val + z := by
    funext i
    simp [response, lift, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
      div_mul_cancel₀ _ (hj v)]
  let vec : Bad → Vec := fun A => ⟨w A, hw A⟩
  let Out := Vec × (ι → σ → F) × (ι → ↥W)
  let enc : Bad × (ι → F) → Out := fun a =>
    (vec a.1, a.1.val + lift (vec a.1) a.2, fun i => ⟨_,hgood a.1 i⟩)
  let recover := fun y : Out => response y.2.1 y.1.val - (fun i => (y.2.2 i).val)
  have inv (a : Bad × (ι → F)) : recover (enc a) = a.2 := by
    change response (a.1.val + lift (vec a.1) a.2) (vec a.1).val -
      response a.1.val (vec a.1).val = a.2
    rw [shift, add_sub_cancel_left]
  have inj : Function.Injective enc := by
    intro a b eq
    have e : a.2 = b.2 := by rw [← inv a, ← inv b, eq]
    have v : vec a.1 = vec b.1 := congrArg Prod.fst eq
    have E : a.1.val + lift (vec a.1) a.2 = b.1.val + lift (vec b.1) b.2 :=
      congrArg (fun y : Out => y.2.1) eq
    rw [e,v] at E
    exact Prod.ext (Subtype.ext (add_right_cancel E)) e
  have h := Nat.card_le_card_of_injective enc inj
  unfold Out Vec at h
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod] at h
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_subtype_compl,
    Fintype.card_subtype_eq,Fintype.card_coe] at h
  rw [count_eq,Nat.card_eq_fintype_card]
  apply h.trans
  rw [Fintype.card_fun,Fintype.card_fun]

variable {q n m D H r : ℕ}

lemma price (hn : 64 ≤ n) (hd : 5 ≤ D) (hq : 25 ≤ q) (lab : n^4 ≤ q^H)
    (cap : H*D ≤ n) (hr : 0 < r) (large : 2*r*n ≤ m)
    {w : ℕ} (size : w^r ≤ q^(r-1)) :
    2 * n^D * (q^n - 1) * w^m ≤ q^m := by
  have top : 2 * n^D ≤ q^n := by
    calc
      _ ≤ n * n^D := by gcongr; omega
      _ = n^(1+D) := by rw [pow_add,pow_one]
      _ ≤ n^(4*D) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (n^4)^D := pow_mul n 4 D
      _ ≤ (q^H)^D := by gcongr
      _ = q^(H*D) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) cap
  have wq : w ≤ q := (Nat.pow_le_pow_iff_left hr.ne').mp
    (size.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have last : q^(2*n) * w^m ≤ q^m := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le large
    rw [show 2*r*n = r*(2*n) by ring,pow_add w,pow_add q (r*(2*n)),← mul_assoc,pow_mul w]
    have big := Nat.pow_le_pow_left size (2*n)
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left wq _)
    apply (Nat.mul_le_mul_left _ big).trans
    rw [← pow_mul,← pow_add,← one_add_mul,show 1+(r-1) = r by omega]
  apply le_trans _ last
  rw [two_mul n,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul top (Nat.sub_le _ _))

end
end TernaryLWE.Extension.Wide
