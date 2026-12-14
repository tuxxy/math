import RepeatWitness

/-! Any rigid matrix stays rigid on replacing one column except on
the zeros of a nonzero polynomial of controlled degree. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

abbrev Four (σ : Type) := {u : σ × σ × σ × σ // Apart u.1 u.2.1 u.2.2.1 u.2.2.2}

def qt (A : ι → σ → F) : (σ → ι → F) →ₗ[F] (Four σ → F) where
  toFun c u := quad (together A c u.val.1) (together A c u.val.2.1)
    (together A c u.val.2.2.1) (together A c u.val.2.2.2)
  map_add' c d := by
    funext u
    simp only [Pi.add_apply,quad,together,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    ring
  map_smul' a c := by
    funext u
    simp only [Pi.smul_apply,smul_eq_mul,quad,together,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    ring

lemma rigid_iff (A : ι → σ → F) : Rigid A ↔ ∀ c, qt A c = 0 → c = 0 := by
  constructor
  · intro h c z
    exact h c (fun i j k l d => congrFun z ⟨(i,j,k,l),d⟩)
  intro h c z
  exact h c (funext fun u => z _ _ _ _ u.property)

variable [Fintype σ] [DecidableEq σ]

def replaceCol (A : ι → σ → F) (s : σ) (x : ι → F) : ι → σ → F :=
  fun i j => if j = s then x i else A i j

lemma column_poly (A : ι → σ → F) (s : σ) (c : σ → ι → F) :
    (fun x => qt (replaceCol A s x) c) ∈ families F ι (Four σ → F) 3 := by
  let R (i : ι) (j : σ) : MvPolynomial ι F := if j = s then X i else C (A i j)
  have bd (i j) : (R i j).totalDegree ≤ 1 := by unfold R; split <;> simp
  have re (i j) (x : ι → F) : eval x (R i j) = replaceCol A s x i j := by
    unfold R replaceCol
    split <;> simp
  let P (i j k l : σ) (h : ι) := C (c i h) * R h j * R h k * R h l
  have small (i j k l : σ) (h : ι) : (P i j k l h).totalDegree ≤ 3 := by
    unfold P
    have := totalDegree_mul (C (c i h)) (R h j)
    have := totalDegree_mul (C (c i h) * R h j) (R h k)
    apply (totalDegree_mul _ _).trans
    have := bd h j
    have := bd h k
    have := bd h l
    simp only [totalDegree_C] at *
    omega
  apply family_pi
  rintro ⟨⟨i,j,k,l⟩,_⟩
  apply scalar_as_family
  refine ⟨∑ h, (P i j k l h + P j i k l h + P k i j l h + P l i j k h),?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro h _
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le (small ..) (small ..))) (small ..))) (small ..))
  intro x
  simp only [map_sum,map_add,P,map_mul,eval_C,re]
  apply Finset.sum_congr rfl
  intro h _
  simp only [together]
  ring

lemma count_le {α : Type} [Fintype α] {p q : α → Prop} (incl : ∀ a, p a → q a) :
    count p ≤ count q := by
  rw [count_eq,count_eq]
  exact Nat.card_le_card_of_injective (fun z => ⟨z.val,incl z.val z.property⟩)
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

variable [Fintype F] [DecidableEq F] {m : ℕ}

theorem replace_count {A : Fin m → σ → F} (h : Rigid A) (s : σ) :
    Fintype.card F * count (fun x => ¬Rigid (replaceCol A s x)) ≤
      (Fintype.card σ * m * 3) * Fintype.card (Fin m → F) := by
  have he : replaceCol A s (fun i => A i s) = A := by
    ext i j
    by_cases e : j = s <;> simp [replaceCol,e]
  obtain ⟨P,ep,bd,ok⟩ := family_det 3 (fun x => qt (replaceCol A s x))
    (fun _ => (0 : F →ₗ[F] (σ → Fin m → F))) (column_poly A s)
    (fun _ => family_const 0) (by simp) (fun i => A i s) (by
      rw [he]
      intro c z
      exact ⟨0,((rigid_iff A).mp h c z).symm⟩)
  have nz : P ≠ 0 := by
    intro e
    simp [e] at ep
  have le : count (fun x => ¬Rigid (replaceCol A s x)) ≤ count (fun x => eval x P = 0) := by
    apply count_le
    intro x hx
    by_contra ne
    apply hx
    apply (rigid_iff _).mpr
    intro c z
    obtain ⟨_,eq⟩ := ok x ne c z
    exact eq.symm
  have dd : P.totalDegree ≤ Fintype.card σ * m * 3 := by
    simpa [Module.finrank_pi_fintype,Module.finrank_pi] using bd
  exact ((Nat.mul_le_mul_left _ le).trans (roots_count P nz)).trans (Nat.mul_le_mul_right _ dd)

end
end TernaryLWE.Extension.First
