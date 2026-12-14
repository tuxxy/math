import TernaryLWESampleGap
import LWEImports

/-! A polynomial of degree d below the characteristic, applied to an
affine form, has a term involving any prescribed d or fewer active
variables. This is a statement about the expanded polynomial. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype σ] [Fintype τ]


omit [Fintype σ] in
lemma chain (P : Polynomial F) (z : MvPolynomial σ F) (i : σ) :
    pderiv i (Polynomial.aeval z P) =
      Polynomial.aeval z (Polynomial.derivative P) * pderiv i z := by
  induction P using Polynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,map_mul,pderiv_mul,ih]
    simp only [map_add,map_mul,Polynomial.aeval_X,Polynomial.derivative_X,mul_one]
    ring

lemma chain_form (P : Polynomial F) (a : σ → F) (b : F) (i : σ) :
    pderiv i (Polynomial.aeval (form a - C b) P) =
      Polynomial.aeval (form a - C b) (Polynomial.derivative P) * C (a i) := by
  rw [chain,map_sub,pderiv_C,sub_zero]
  congr 1
  simp [form,map_sum,Pi.single_apply,mul_ite]

variable {q d : ℕ} [CharP F q]

lemma derivative_step (P : Polynomial F) (deg : P.natDegree = d+1) (lt : d+1 < q) :
    Polynomial.derivative P ≠ 0 ∧ (Polynomial.derivative P).natDegree = d := by
  have pos : P ≠ 0 := by intro h; simp [h] at deg
  have nz : ((d: F) + 1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact (CharP.cast_eq_zero_iff F q _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) lt)
  have dn : (Polynomial.derivative P).coeff d ≠ 0 := by
    rw [Polynomial.coeff_derivative,← deg,Polynomial.coeff_natDegree]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr pos) nz
  exact ⟨fun h => dn (by simp [h]),le_antisymm
    ((Polynomial.natDegree_derivative_le P).trans (by omega))
    (Polynomial.le_natDegree_of_ne_zero dn)⟩

theorem affine_support (a : σ → F) (b : F) (h : ∃ i, a i ≠ 0)
    (P : Polynomial F) (nz : P ≠ 0) (deg : P.natDegree = d) (lt : d < q)
    (T : Finset σ) (sub : ∀ i ∈ T, a i ≠ 0) (len : T.card ≤ d) :
    ∃ e ∈ (Polynomial.aeval (form a - C b) P).support, T ⊆ e.support := by
  induction d generalizing P T with
  | zero =>
    have eq := Polynomial.eq_C_of_natDegree_eq_zero deg
    have ne : P.coeff 0 ≠ 0 := fun h => nz (eq.trans (by simp [h]))
    rw [eq,Polynomial.aeval_C,algebraMap_eq,support_C,ite_eq_right ne]
    exact ⟨0,Finset.mem_singleton_self _,by simp [Finset.card_eq_zero.mp (show T.card = 0 by omega)]⟩
  | succ d ih =>
    obtain ⟨i,hi,small⟩ : ∃ i, a i ≠ 0 ∧ (T.erase i).card ≤ d := by
      by_cases empty : T = ∅
      · obtain ⟨i,hi⟩ := h
        exact ⟨i,hi,by simp [empty]⟩
      obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp empty
      exact ⟨i,sub i hi,by rw [Finset.card_erase_of_mem hi]; omega⟩
    obtain ⟨nonzero,eq⟩ := derivative_step P deg lt
    obtain ⟨e,he,inc⟩ := ih _ nonzero eq (by omega) (T.erase i)
      (fun j hj => sub j (Finset.mem_of_mem_erase hj)) small
    have dn : (pderiv i (Polynomial.aeval (form a - C b) P)).coeff e ≠ 0 := by
      rw [chain_form,mul_comm,MvPolynomial.coeff_C_mul]
      exact mul_ne_zero hi (mem_support_iff.mp he)
    rw [coeff_pderiv] at dn
    refine ⟨e + Finsupp.single i 1,mem_support_iff.mpr (left_ne_zero_of_mul dn),?_⟩
    rw [Finsupp.support_add_eq_union,Finsupp.support_single i (by decide : (1:ℕ) ≠ 0)]
    intro j hj
    by_cases ne : j = i
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr ne)
    exact Finset.mem_union_left _ (inc (Finset.mem_erase.mpr ⟨ne,hj⟩))

end
end TernaryLWE.Extension.Wide
