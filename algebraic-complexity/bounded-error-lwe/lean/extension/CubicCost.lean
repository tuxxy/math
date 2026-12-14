import SampleUse

/-! A cubic with h active variables displays all h choose 3 squarefree
triples, independently of its affine offset. -/
namespace TernaryLWE.Extension
open MvPolynomial
open scoped Classical
noncomputable section

variable {F σ : Type} [Field F] [DecidableEq σ]

omit [DecidableEq σ] in
lemma commute (v w : σ → F) (p : Fn σ F) : diff v (diff w p) = diff w (diff v p) := by
  ext x
  simp only [diff_at, add_assoc, add_comm v w]
  abel

lemma missing (c : F) (a : σ →₀ ℕ) {i : σ} (h : i ∉ a.support) :
    diff (unitRow i) (values (monomial a c)) = 0 := by
  ext x
  simp only [diff_at, values_at, eval_monomial, Finsupp.prod, Pi.zero_apply, sub_eq_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have ne : j ≠ i := fun e => h (e ▸ hj)
  simp [unitRow,ne]

variable [Fintype σ]

lemma mixed (a : σ → F) (b : F) (i j k : σ) :
    diff (unitRow i) (diff (unitRow j) (diff (unitRow k) (values (sample a b)))) 0 =
      6 * a i * a j * a k := by
  have step (x : σ → F) (l : σ) :
      eval (x + unitRow l) (form a) = eval x (form a) + a l := by
    simp [form, mul_add, Finset.sum_add_distrib, unitRow,Pi.single_apply,mul_ite]
  simp only [diff_at,values_at]
  simp only [sample,cube,map_sub,map_pow,eval_C,step]
  ring

def active [DecidableEq F] (a : σ → F) := Finset.univ.filter fun i => a i ≠ 0

variable [DecidableEq F]

lemma triple_present (six : (6:F) ≠ 0) (a : σ → F) (b : F) (S : Finset σ)
    (h : S ∈ (active a).powersetCard 3) :
    S ∈ (sample a b).support.image Finsupp.support := by
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp h
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp card
  have non (l : σ) (hl : l ∈ ({i,j,k} : Finset σ)) : a l ≠ 0 :=
    (Finset.mem_filter.mp (sub hl)).2
  by_contra absent
  have van : diff (unitRow i) (diff (unitRow j) (diff (unitRow k) (values (sample a b)))) = 0 := by
    rw [← support_sum_monomial_coeff (sample a b),map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro d hd
    by_cases hk : k ∈ d.support
    · by_cases hj : j ∈ d.support
      · by_cases hi : i ∈ d.support
        · exfalso
          apply absent
          apply Finset.mem_image.mpr
          refine ⟨d,hd,?_⟩
          exact (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,hi,hj,hk] :
              ({i,j,k} : Finset σ) ⊆ d.support)
            ((support_card _ hd).trans ((sample_degree a b).trans card.ge))).symm
        · rw [commute,commute (unitRow i),missing _ _ hi,map_zero,map_zero]
      · rw [commute (unitRow j),missing _ _ hj,map_zero,map_zero]
    · rw [missing _ _ hk,map_zero,map_zero]
  have z := mixed a b i j k
  rw [van,Pi.zero_apply] at z
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero six (non i (by simp)))
    (non j (by simp))) (non k (by simp))) z.symm

theorem cubic_cost (six : (6:F) ≠ 0) (a : σ → F) (b : F) :
    (active a).card.choose 3 ≤ (sample a b).support.card := by
  rw [← Finset.card_powersetCard]
  exact (Finset.card_le_card (fun S h => triple_present six a b S h)).trans
    Finset.card_image_le

end
end TernaryLWE.Extension
