import TernaryLWEMasks
import LWEImports

/-! A uniform basis in the first block costs at most a factor of two.
The remaining rows need no independence assumption after a basis has
been fixed. Their change of variables is a bijection. -/
namespace TernaryLWE
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype τ] [DecidableEq τ]

def unitRow (i : τ) : τ → F := Pi.single i 1

theorem expand_row (x : τ → F) : ∑ i, x i • unitRow i = x := by
  ext j
  simp [Finset.sum_apply, unitRow, Pi.single_apply, smul_eq_mul]

theorem form_unit (i : τ) : form (unitRow i) = (X i : MvPolynomial τ F) := by
  simp [form, unitRow, Pi.single_apply, apply_ite C]

def changeVars (E : (τ → F) ≃ₗ[F] (τ → F)) : MvPolynomial τ F →ₐ[F] MvPolynomial τ F :=
  aeval fun i => form (E (unitRow i))

theorem change_form (E : (τ → F) ≃ₗ[F] (τ → F)) (a : τ → F) :
    changeVars E (form a) = form (E a) := by
  have eq : E a = ∑ i, a i • E (unitRow i) := by
    conv_lhs => rw [← expand_row a, map_sum]
    simp only [map_smul]
  conv_rhs => rw [eq]
  simp only [form, changeVars, map_sum, map_mul, aeval_C, aeval_X,
    algebraMap_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem change_inj (E : (τ → F) ≃ₗ[F] (τ → F)) : Function.Injective (changeVars E) := by
  have e : (changeVars E.symm).comp (changeVars E) = AlgHom.id F _ := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    have x : changeVars E (X i) = form (E (unitRow i)) := aeval_X _ _
    rw [x, change_form, LinearEquiv.symm_apply_apply, form_unit]
    rfl
  exact Function.LeftInverse.injective (g := changeVars E.symm) fun x => DFunLike.congr_fun e x

theorem change_le (E : (τ → F) ≃ₗ[F] (τ → F)) (p : MvPolynomial τ F) :
    (changeVars E p).totalDegree ≤ p.totalDegree := by
  calc
    _ = (∑ a ∈ p.support, changeVars E (monomial a (p.coeff a))).totalDegree := by
      rw [← map_sum, support_sum_monomial_coeff]
    _ ≤ _ := by
      apply totalDegree_finsetSum_le
      intro a ha
      rw [changeVars, aeval_monomial, algebraMap_eq]
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add, Finsupp.prod]
      apply (totalDegree_finsetProd _ _).trans
      apply le_trans _ (le_totalDegree ha)
      exact Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (form_degree _)).trans (by simp))

variable [DecidableEq F]

omit [Fintype τ] [DecidableEq τ] in
theorem ternary_grid (hF : (ternary F).card = 3) (i : τ) :
    gridEquation (ternary F) i = cube (X i) := by
  have ne : (1:F) ≠ -1 := by
    intro h
    unfold ternary at hF
    have hh : ({0, 1, -1} : Finset F) = {0, 1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [← h]
      tauto
    rw [hh] at hF
    simp at hF
  simp [gridEquation, ternary, ne, cube]
  ring

def extend (B : τ → τ → F) (A : ι → τ → F) : τ ⊕ ι → τ → F :=
  Sum.elim B A

variable [Fintype F]

theorem move_hard (hF : (ternary F).card = 3) (D : ℕ) (hD : 3 ≤ D)
    (E : (τ → F) ≃ₗ[F] (τ → F)) (A : ι → τ → F)
    (hard : Hard (system (extend (fun i => E (unitRow i)) (E ∘ A))) D) :
    Hard (augmented A) D := by
  intro b p hp low
  let c : τ ⊕ ι → F := Sum.elim (fun _ => 0) b
  let B := extend (fun i => E (unitRow i)) (E ∘ A)
  have seed (u) (hu : u ∈ augmented A b) (_ : u.totalDegree ≤ D) :
      changeVars E u ∈ cappedSpace (system B c) D := by
    rcases hu with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · have eq : changeVars E (sample (A i) (b i)) = sample (B (.inr i)) (c (.inr i)) := by
        simp only [sample, cube, map_sub, map_pow, change_form, algHom_C, algebraMap_eq]
        rfl
      rw [eq]
      exact mem_cappedSpace_of_input (Or.inl ⟨.inr i,rfl⟩) ((sample_degree _ _).trans hD)
    · have eq : changeVars E (gridEquation (ternary F) i) = sample (B (.inl i)) (c (.inl i)) := by
        rw [ternary_grid hF]
        simp [cube, sample, changeVars, B, extend, c]
      rw [eq]
      exact mem_cappedSpace_of_input (Or.inl ⟨.inl i,rfl⟩) ((sample_degree _ _).trans hD)
  apply change_inj E
  rw [map_zero]
  exact hard c _ (TernaryLWEBooleanTransfer.mem_cappedSpace_after_substitution (factor := 1) (changeVars E)
    (by simp : 1 * D ≤ D) (fun u => by simpa using change_le E u) seed hp)
    ((change_le E p).trans low)

private theorem basis_arithmetic (q n : ℕ) (hq : 3 ≤ q) :
    (q^n)^n ≤ 2 * ∏ i : Fin n, (q^n - q^i.val) := by
  let N := q^n
  have pos : 0 < N := pow_pos (by omega) _
  have aux (k : ℕ) (hk : k ≤ n) :
      (N - ∑ i ∈ Finset.range k, q^i) * N^k ≤
      N * ∏ i ∈ Finset.range k, (N-q^i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have sq : q^k ≤ N := Nat.pow_le_pow_right (by omega) (by omega)
      have bound : (N - ((∑ i ∈ Finset.range k, q^i) + q^k)) * N ≤
          (N - ∑ i ∈ Finset.range k, q^i) * (N-q^k) := by
        generalize ∑ i ∈ Finset.range k, q^i = a
        by_cases ha : N ≤ a+q^k
        · rw [Nat.sub_eq_zero_of_le ha, zero_mul]
          exact Nat.zero_le _
        have eq : N - (a+q^k) = N-a-q^k := by omega
        rw [eq, Nat.mul_sub, Nat.sub_mul]
        exact Nat.sub_le_sub_left (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
      rw [Finset.sum_range_succ, Finset.prod_range_succ, pow_succ]
      calc
        _ = (N - ((∑ i ∈ Finset.range k, q^i) + q^k)) * N * N^k := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ bound).trans (by
          rw [mul_right_comm, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (ih (by omega)))
  have half : 2 * ∑ i ∈ Finset.range n, q^i ≤ N := by
    unfold N
    have e := geom_sum_mul_of_one_le (show 1 ≤ q by omega) n
    exact (Nat.mul_le_mul_left _ (show 2 ≤ q-1 by omega) |>.trans (e.le.trans (Nat.sub_le _ _))) |>.trans' (le_of_eq (mul_comm _ _))
  rw [Fin.prod_univ_eq_prod_range (fun i => q^n - q^i)]
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ 2 * (N - ∑ i ∈ Finset.range n, q^i) * N^n :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 2 * ((N - ∑ i ∈ Finset.range n, q^i) * N^n) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 2 (aux n le_rfl)).trans (by unfold N; exact le_of_eq (by ring))


abbrev Bases (τ F : Type) [Fintype τ] [Field F] :=
  {s : Fin (Fintype.card τ) → τ → F // LinearIndependent F s}

def basisMove (b : Bases τ F) : (τ → F) ≃ₗ[F] (τ → F) :=
  (basisOfPiSpaceOfLinearIndependent (b.2.comp _ (Fintype.equivFin τ).injective)).equivFun.symm

omit [DecidableEq F] [Fintype F] in
theorem basisMove_unit (b : Bases τ F) (i : τ) :
    basisMove b (unitRow i) = b.1 (Fintype.equivFin τ i) := by
  rw [basisMove, Module.Basis.equivFun_symm_apply]
  simp [unitRow, Pi.single_apply, coe_basisOfPiSpaceOfLinearIndependent, ite_smul]

omit [DecidableEq F] [DecidableEq τ] in
theorem many_bases (q : 3 ≤ Fintype.card F) :
    Nat.card (τ → τ → F) ≤ 2 * Nat.card (Bases τ F) := by
  have b := card_linearIndependent (K := F) (V := τ → F) (k := Fintype.card τ)
    (by rw [Module.finrank_fintype_fun_eq_card])
  rw [Module.finrank_fintype_fun_eq_card] at b
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    show Nat.card (Bases τ F) = _ from b]
  exact basis_arithmetic _ _ q

def easy (D : ℕ) (A : ι → τ → F) := ¬Hard (system A) D
def augEasy (D : ℕ) (A : ι → τ → F) := ¬Hard (augmented A) D

variable [Fintype ι] [DecidableEq ι]

theorem basis_count (hF : (ternary F).card = 3) (D : ℕ) (hD : 3 ≤ D) :
    Nat.card (Bases τ F) * count (augEasy (F := F) (τ := τ) (ι := ι) D) ≤
      count (easy (F := F) (τ := τ) (ι := τ ⊕ ι) D) := by
  let Bad := { A : ι → τ → F // augEasy D A }
  let More := { A : τ ⊕ ι → τ → F // easy D A }
  let pack : Bases τ F × Bad → More := fun z =>
    ⟨extend (fun i => basisMove z.1 (unitRow i)) (basisMove z.1 ∘ z.2.1),
      fun h => z.2.2 (move_hard hF D hD _ _ h)⟩
  rw [count_eq, count_eq, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective pack
  rintro ⟨b,a⟩ ⟨c,d⟩ he
  have H := congrArg Subtype.val he
  have eq : b = c := by
    apply Subtype.ext
    funext j
    obtain ⟨i,rfl⟩ := (Fintype.equivFin τ).surjective j
    simpa [pack, extend, basisMove_unit] using congrFun H (.inl i)
  subst c
  congr 1
  apply Subtype.ext
  funext j
  exact (basisMove b).injective (congrFun H (.inr j))

/-- The probability of failure with coordinate cubics is at most twice
the failure probability for the usual independent rows. -/
theorem augmented_transfer (hF : (ternary F).card = 3) (D u v : ℕ) (hD : 3 ≤ D)
    (h : v * count (easy (F := F) (τ := τ) (ι := τ ⊕ ι) D) ≤
      u * Fintype.card (τ ⊕ ι → τ → F)) :
    v * count (augEasy (F := F) (τ := τ) (ι := ι) D) ≤
      2 * u * Fintype.card (ι → τ → F) := by
  have q : 3 ≤ Fintype.card F := hF ▸ Finset.card_le_univ (ternary F)
  have he := Nat.card_congr (Equiv.sumArrowEquivProdArrow τ ι (τ → F))
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := τ ⊕ ι → τ → F),
    Nat.card_eq_fintype_card (α := ι → τ → F)] at he
  rw [he] at h
  have nb := many_bases (τ := τ) q
  apply le_of_mul_le_mul_left _ (Nat.card_pos (α := τ → τ → F))
  calc
    _ ≤ 2 * Nat.card (Bases τ F) * (v * count (augEasy (ι := ι) (τ := τ) (F := F) D)) :=
      Nat.mul_le_mul_right _ nb
    _ = 2 * (v * (Nat.card (Bases τ F) * count (augEasy (ι := ι) (τ := τ) (F := F) D))) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_left v
      (basis_count (τ := τ) (ι := ι) hF D hD)).trans h)).trans (le_of_eq (by ring))

end
end TernaryLWE
