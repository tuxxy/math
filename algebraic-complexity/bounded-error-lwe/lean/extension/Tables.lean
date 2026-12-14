import Faces

/-! A table stores a linear combination of input cubics at each
multiplier support. Multipliers are indicators on the scaled cube. -/
namespace TernaryLWE.Extension
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]

abbrev Table (σ ι F : Type) := Finset σ → ι → F

def col (A : ι → σ → F) (b : ι → F) (x : σ → F) (T : Finset σ) :
    (ι → F) →ₗ[F] FaceFn σ F where
  toFun c := ∑ h, c h • gate T (onFaces x (sample (A h) (b h)))
  map_add' c e := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a c := by simp [mul_smul,Finset.smul_sum]

def render (A : ι → σ → F) (b : ι → F) (x : σ → F) :
    Table σ ι F →ₗ[F] FaceFn σ F where
  toFun c := ∑ T, col A b x T (c T)
  map_add' c e := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum]

def Fits (L : Finset σ → Prop) (d : ℕ) (c : Table σ ι F) :=
  ∀ T, c T ≠ 0 → L T ∧ T.card < d

def Rep (L : Finset σ → Prop) (A : ι → σ → F) (b : ι → F) (x : σ → F)
    (d : ℕ) (f : FaceFn σ F) : Prop :=
  ∃ c, Fits L d c ∧ ∀ U, L U → f U = render A b x c U

variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {f g : FaceFn σ F} {p : MvPolynomial σ F}

lemma col_eval (A : ι → σ → F) (b : ι → F) (x : σ → F) (T U : Finset σ) (c : ι → F) :
    col A b x T c U =
      if T ⊆ U then ∑ h, c h * eval (base U x) (sample (A h) (b h)) else 0 := by
  by_cases inc : T ⊆ U <;> simp [col,Finset.sum_apply,gate,onFaces,inc]

lemma Rep.change (h : Rep L A b x d f) (eq : ∀ U, L U → g U = f U) : Rep L A b x d g := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc,fun U hu => (eq U hu).trans (he U hu)⟩

lemma rep_zero : Rep L A b x d 0 := ⟨0,fun _ ne => False.elim (ne rfl),by simp⟩

lemma Rep.add (hf : Rep L A b x d f) (hg : Rep L A b x d g) : Rep L A b x d (f+g) := by
  obtain ⟨c,hc,he⟩ := hf
  obtain ⟨a,ha,hh⟩ := hg
  refine ⟨c+a,?_,fun U hu => by simp [he U hu,hh U hu]⟩
  intro T ne
  by_cases h : c T = 0
  · exact ha T (by simpa [h] using ne)
  exact hc T h

lemma Rep.smul (a : F) (hf : Rep L A b x d f) : Rep L A b x d (a • f) := by
  obtain ⟨c,hc,he⟩ := hf
  exact ⟨a • c,fun T ne => hc T (fun h => ne (by simp [h])),
    fun U hu => by simp [he U hu]⟩

lemma rep_sum (a : Finset (Finset σ)) (z : Finset σ → FaceFn σ F)
    (h : ∀ T ∈ a, Rep L A b x d (z T)) :
    Rep L A b x d (∑ T ∈ a, z T) := by
  induction a using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact rep_zero
  | @insert T a ht ih =>
    rw [Finset.sum_insert ht]
    exact (h T (by simp)).add (ih (fun U hu => h U (by simp [hu])))

lemma rep_col (T : Finset σ) (c : ι → F) (ok : L T) (small : T.card < d) :
    Rep L A b x d (col A b x T c) := by
  refine ⟨Pi.single T c,?_,?_⟩
  · intro U ne
    by_cases h : U = T
    · exact h.symm ▸ (show L T ∧ T.card < d from ⟨ok,small⟩)
    exact False.elim (ne (by simp [h]))
  intro U _
  change _ = (∑ V, col A b x V ((Pi.single T c : Table σ ι F) V)) U
  rw [Finset.sum_eq_single T]
  · simp
  · intro V _ ne
    simp [ne]
  simp

lemma Rep.seed [Fintype F] [DecidableEq ι] (th : Thick L s B) (hd : 0 < d)
    (seed : p ∈ system A b) : Rep L A b x d (onFaces x p) := by
  rcases seed with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · apply (rep_col ∅ (unitRow i) (th.pairs _ (by simp)) (by simpa)).change
    intro U _
    simp [col_eval,onFaces,unitRow,Pi.single_apply,ite_mul]
  apply rep_zero.change
  intro U _
  exact eval_gridEquation_eq_zero _ _ _ (Finset.mem_univ _)

def bump (x : σ → F) (i : σ) : FaceFn σ F →ₗ[F] FaceFn σ F where
  toFun f U := base U x i * f U
  map_add' f g := by ext; simp [mul_add]
  map_smul' a f := by ext; simp [mul_left_comm]

lemma Rep.bumped (th : Thick L s B) (h : Rep L A b x d f) (i : σ) :
    Rep L A b x (d+1) (bump x i f) := by
  obtain ⟨c,hc,he⟩ := h
  suffices hh : Rep L A b x (d+1) (bump x i (render A b x c)) by
    exact hh.change (fun U hu => by simp [bump,he U hu])
  change Rep L A b x (d+1) (bump x i (∑ T, col A b x T (c T)))
  rw [map_sum]
  apply rep_sum
  intro T _
  by_cases h : c T = 0
  · rw [h,map_zero,map_zero]; exact rep_zero
  have eq (U : Finset σ) : bump x i (col A b x T (c T)) U =
      col A b x (insert i T) (x i • c T) U := by
    change base U x i * _ = _
    rw [col_eval,col_eval]
    by_cases h₁ : i ∈ U <;> by_cases h₂ : T ⊆ U <;>
      simp [Finset.insert_subset_iff,base,h₁,h₂,Finset.mul_sum,mul_assoc]
  by_cases ok : L (insert i T)
  · have hs := (hc T h).2
    exact (rep_col _ _ ok (by have := Finset.card_insert_le i T; omega)).change
      (fun U _ => eq U)
  apply rep_zero.change
  intro U hu
  rw [eq,col_eval,ite_eq_right (fun sub => ok (th.down sub hu))]
  rfl

end
end TernaryLWE.Extension
