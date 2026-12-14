import TernaryLWEConsequences

/-! Exact bounds for the two exceptional events unrelated to syzygies.
The single matrix event for recovery covers every planted right-hand side. -/
namespace TernaryLWE
open MvPolynomial
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [DecidableEq F] [Fintype σ]

def response (A : ι → σ → F) (x : σ → F) : ι → F :=
  fun i => ∑ j, A i j * x j

def offsets (A : ι → σ → F) (s : σ → F) (e : ι → F) := response A s + e

theorem is_error (A : ι → σ → F) (b : ι → F) (x : σ → F) :
    solves A b x ↔ ∀ i, b i - response A x i ∈ ternary F := by
  have fac (u : F) : u^3-u = u*(u-1)*(u+1) := by ring
  have err (u v : F) : (u-v)^3 - (u-v) = 0 ↔ v-u ∈ ternary F := by
    rw [fac]
    simp only [mul_eq_zero, ternary, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((h|h)|h)
      · left; linear_combination -h
      · right; right; linear_combination -h
      · right; left; linear_combination -h
    · rintro (h|h|h)
      · left; left; linear_combination -h
      · right; linear_combination -h
      · left; right; linear_combination -h
  simp only [solves, sample, cube, form, map_sub, map_pow, map_sum, map_mul, eval_C,
    eval_X, response, err]

theorem planted_solves (A : ι → σ → F) (s : σ → F) (e : ι → F)
    (he : ∀ i, e i ∈ ternary F) : solves A (offsets A s e) s := by
  rw [is_error]
  simpa [offsets] using he

def differences (F : Type) [Field F] [DecidableEq F] : Finset F := {0, 1, -1, 2, -2}

theorem diff_mem {u v : F} (hu : u ∈ ternary F) (hv : v ∈ ternary F) :
    u - v ∈ differences F := by
  simp only [ternary, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    simp only [differences, Finset.mem_insert, Finset.mem_singleton] <;>
    first | left; ring1 | right; left; ring1 | right; right; left; ring1 |
      right; right; right; left; ring1 | right; right; right; right; ring1

def Collision (A : ι → σ → F) : Prop :=
  ∃ w : σ → F, w ≠ 0 ∧ ∀ i, response A w i ∈ differences F

theorem unique_planted (A : ι → σ → F) (clean : ¬Collision A) (s : σ → F) (e : ι → F)
    (he : ∀ i, e i ∈ ternary F) : ∀ x, solves A (offsets A s e) x → x = s := by
  intro x hx
  by_contra ne
  apply clean
  refine ⟨x-s,sub_ne_zero.mpr ne,fun i => ?_⟩
  have h := diff_mem (he i) ((is_error _ _ _).mp hx i)
  rw [show response A (x-s) i = e i - (offsets A s e i - response A x i) by
        simp only [response, offsets, Pi.sub_apply, Pi.add_apply, mul_sub, Finset.sum_sub_distrib]
        ring]
  exact h

variable [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq σ]

omit [DecidableEq σ] in
theorem satisfiable_count (A : ι → σ → F) :
    count (fun b => ∃ x, solves A b x) ≤ Fintype.card F ^ Fintype.card σ * 3 ^ Fintype.card ι := by
  classical
  let T := {b // ∃ x, solves A b x}
  choose s hs using fun b : T => b.property
  let enc : T → (σ → F) × (ι → ↥(ternary F)) := fun b =>
    (s b,fun i => ⟨b.val i - response A (s b) i, (is_error _ _ _).mp (hs b) i⟩)
  have inj : Function.Injective enc := by
    intro b c h
    have e : s b = s c := congrArg Prod.fst h
    apply Subtype.ext
    funext i
    have ht : b.val i - response A (s b) i = c.val i - response A (s c) i :=
      congrArg (fun u : (σ → F) × (ι → ↥(ternary F)) => (u.2 i).val) h
    rw [e] at ht
    exact sub_left_inj.mp ht
  rw [count_eq]
  apply (Nat.card_le_card_of_injective enc inj).trans
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_eq_fintype_card (α := ↥(ternary F)),
    Fintype.card_coe, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (by simp)) _)

/-- Encode a colliding matrix and arbitrary vector by a nonzero
difference, a translated matrix, and the five-valued response. -/
theorem collision_count :
    count (Collision (F := F) (ι := ι) (σ := σ)) * Fintype.card F ^ Fintype.card ι ≤
      (Fintype.card F ^ Fintype.card σ - 1) *
      (Fintype.card (ι → σ → F) * 5 ^ Fintype.card ι) := by
  let Bad := {A : ι → σ → F // Collision A}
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
  let Out := Vec × (ι → σ → F) × (ι → ↥(differences F))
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
  have bd : (differences F).card ≤ 5 := by
    unfold differences
    iterate 4
      apply (Finset.card_insert_le _ _).trans
      apply Nat.add_le_add_right
    simp
  rw [count_eq, Nat.card_eq_fintype_card]
  apply h.trans
  rw [Fintype.card_fun, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bd _))

end
end TernaryLWE
