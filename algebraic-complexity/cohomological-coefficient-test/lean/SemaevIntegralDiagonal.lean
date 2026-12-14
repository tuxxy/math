module

public import SemaevPolarization
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic

/-!
# Prime-to-characteristic congruences

An integral symmetric matrix becomes diagonal under an integral congruence
whose determinant is prime to any prescribed odd prime.
-/

public section

namespace SemaevGeometry

open Matrix

universe u

variable {p : ℕ} [Fact p.Prime]
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Pull a symmetric matrix back along an integral change of coordinates. -/
def integralCongruence (P A : Matrix α α ℤ) : Matrix α α ℤ := Pᵀ * A * P

omit [DecidableEq α] in
private theorem integralCongruence_comp (P Q A : Matrix α α ℤ) :
    integralCongruence Q (integralCongruence P A) = integralCongruence (P * Q) A := by
  simp [integralCongruence, transpose_mul, Matrix.mul_assoc]

omit [DecidableEq α] in
private theorem integralCongruence_symm (P : Matrix α α ℤ) {A : Matrix α α ℤ}
    (hA : A.IsSymm) : (integralCongruence P A).IsSymm := by
  simp [IsSymm, integralCongruence, transpose_mul, hA.eq, Matrix.mul_assoc]

omit [DecidableEq α] in
private theorem integralCongruence_smul (P A : Matrix α α ℤ) (a : ℤ) :
    integralCongruence P (a • A) = a • integralCongruence P A := by
  unfold integralCongruence
  rw [Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq α] in
private theorem integralCongruence_submatrix {β : Type u} [Fintype β]
    (e : β ≃ α) (P A : Matrix α α ℤ) :
    integralCongruence (P.submatrix e e) (A.submatrix e e) =
      (integralCongruence P A).submatrix e e := by
  simp [integralCongruence, transpose_submatrix, submatrix_mul_equiv]

private theorem detCast_mul (P Q : Matrix α α ℤ)
    (hP : (P.det : ZMod p) ≠ 0) (hQ : (Q.det : ZMod p) ≠ 0) :
    ((P * Q).det : ZMod p) ≠ 0 := by
  rw [det_mul, Int.cast_mul]
  exact mul_ne_zero hP hQ

-- Strip common factors of the characteristic until an entry has nonzero reduction.
omit [DecidableEq α] in
private theorem nonzero_divide_until_primitive (A : Matrix α α ℤ) (i j : α) (h : A i j ≠ 0) :
    ∃ a : ℤ, a ≠ 0 ∧ ∃ B : Matrix α α ℤ,
      A = a • B ∧ ∃ i j, (B i j : ZMod p) ≠ 0 := by
  have prime : p.Prime := Fact.out
  let goal (s : ℕ) : Prop := ∀ A : Matrix α α ℤ, A i j ≠ 0 → (A i j).natAbs = s →
    ∃ a : ℤ, a ≠ 0 ∧ ∃ B : Matrix α α ℤ,
      A = a • B ∧ ∃ i j, (B i j : ZMod p) ≠ 0
  suffices ∀ s, goal s from this (A i j).natAbs A h rfl
  intro initial
  refine Nat.strong_induction_on initial ?_
  intro s ih A h hsize
  by_cases hA : ∃ i j, (A i j : ZMod p) ≠ 0
  · exact ⟨1, one_ne_zero, A, (one_smul ℤ A).symm, hA⟩
  · push Not at hA
    have hd (i j : α) : (p : ℤ) ∣ A i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hA i j)
    choose B hB using hd
    have hEq : A = (p : ℤ) • Matrix.of B := Matrix.ext hB
    have hBne : B i j ≠ 0 := by
      intro z
      exact h (by simp [hB, z])
    have hAbs : (A i j).natAbs = p * (B i j).natAbs := by
      rw [hB, Int.natAbs_mul, Int.natAbs_natCast]
    have hlt : (B i j).natAbs < s := by
      rw [← hsize, hAbs]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right prime.one_lt (Int.natAbs_pos.mpr hBne)
    obtain ⟨a, ha, C, hC, hp⟩ := ih _ hlt (Matrix.of B) hBne rfl
    refine ⟨(p : ℤ) * a, mul_ne_zero (by exact_mod_cast prime.ne_zero) ha, C, ?_, hp⟩
    rw [hEq, hC, smul_smul]

/-- A primitive symmetric matrix admits a primitive diagonal pivot after at most one shear. -/
private theorem primitive_diagonal_pivot (two : (2 : ZMod p) ≠ 0) (A : Matrix α α ℤ)
    (hA : A.IsSymm) (hp : ∃ i j, (A i j : ZMod p) ≠ 0) :
    ∃ P : Matrix α α ℤ, (P.det : ZMod p) ≠ 0 ∧
      ∃ i, ((integralCongruence P A) i i : ZMod p) ≠ 0 := by
  by_cases had : ∃ i, (A i i : ZMod p) ≠ 0
  · obtain ⟨i, hi⟩ := had
    exact ⟨1, by simp, i, by simpa [integralCongruence] using hi⟩
  · push Not at had
    obtain ⟨i, j, hij⟩ := hp
    have ne : i ≠ j := fun h => hij (h ▸ had i)
    let P : Matrix α α ℤ := Matrix.transvection i j 1
    have ht : Pᵀ = Matrix.transvection j i 1 := by simp [P, Matrix.transvection, transpose_single]
    refine ⟨P, by simp [P, ne], j, ?_⟩
    have diag : integralCongruence P A j j = A j j + A i j + A j i + A i i := by
      unfold integralCongruence
      rw [ht]
      rw [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same,
        Matrix.transvection_mul_apply_same]
      ring
    rw [diag, Int.cast_add, Int.cast_add, Int.cast_add, had j, had i, hA.apply i j,
      zero_add, add_zero, ← two_mul]
    exact mul_ne_zero two hij

private theorem block_diagonalize_pivot {β : Type u} [Fintype β] [DecidableEq β]
    (A : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℤ) (ha : A.IsSymm)
    (h : (A (.inl PUnit.unit) (.inl PUnit.unit) : ZMod p) ≠ 0) :
    ∃ P : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℤ, (P.det : ZMod p) ≠ 0 ∧
      ∃ B : Matrix PUnit PUnit ℤ, ∃ C : Matrix β β ℤ, C.IsSymm ∧
        integralCongruence P A = Matrix.fromBlocks B 0 0 C := by
  let a := A (.inl PUnit.unit) (.inl PUnit.unit)
  let P := Matrix.fromBlocks (1 : Matrix PUnit PUnit ℤ) (-A.toBlocks₁₂)
    (0 : Matrix β PUnit ℤ) (a • (1 : Matrix β β ℤ))
  let B := integralCongruence P A
  have hdet : (P.det : ZMod p) ≠ 0 := by
    simp only [P, det_fromBlocks_zero₂₁, det_one, one_mul, det_smul, mul_one, Int.cast_pow]
    exact pow_ne_zero _ h
  have hu : A.toBlocks₁₁ = a • (1 : Matrix PUnit PUnit ℤ) := by
    ext i j
    cases i
    cases j
    simp [a, Matrix.toBlocks₁₁]
  have htop : B.toBlocks₁₂ = 0 := by
    have h' := A.fromBlocks_toBlocks
    unfold B integralCongruence P
    rw [← h', fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₁₂]
    simp only [hu, transpose_one, transpose_zero, Matrix.one_mul, Matrix.zero_mul, add_zero,
      toBlocks_fromBlocks₁₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_neg,
      neg_add_cancel]
  have hB : B.IsSymm := integralCongruence_symm P ha
  have hbot : B.toBlocks₂₁ = 0 := by
    ext i j
    change B (.inr i) (.inl j) = 0
    rw [hB.apply (.inl j) (.inr i)]
    exact congrFun (congrFun htop j) i
  refine ⟨P, hdet, B.toBlocks₁₁, B.toBlocks₂₂, Matrix.IsSymm.ext (fun i j => hB.apply _ _), ?_⟩
  simpa only [htop, hbot] using B.fromBlocks_toBlocks.symm

private theorem diagonalize_block {β : Type u} [Fintype β] [DecidableEq β]
    (A : Matrix PUnit PUnit ℤ) (D T : Matrix β β ℤ)
    (h : (T.det : ZMod p) ≠ 0) (hT : (integralCongruence T D).IsDiag) :
    ∃ P : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℤ, (P.det : ZMod p) ≠ 0 ∧
      (integralCongruence P (Matrix.fromBlocks A 0 0 D)).IsDiag := by
  refine ⟨Matrix.fromBlocks (1 : Matrix PUnit PUnit ℤ) 0 0 T, by simpa [det_fromBlocks_zero₂₁], ?_⟩
  simpa [integralCongruence, fromBlocks_multiply, fromBlocks_transpose] using
    (Matrix.isDiag_of_subsingleton A).fromBlocks hT

/-- Diagonalization by a congruence whose determinant does not vanish modulo the prescribed
odd prime. No nondegeneracy hypothesis is required. -/
theorem integral_congruence_diagonal (two : (2 : ZMod p) ≠ 0)
    (A : Matrix α α ℤ) (hA : A.IsSymm) :
    ∃ P : Matrix α α ℤ, (P.det : ZMod p) ≠ 0 ∧ (integralCongruence P A).IsDiag := by
  let goal (n : ℕ) : Prop := ∀ {β : Type u} [Fintype β] [DecidableEq β],
    Fintype.card β ≤ n → ∀ A : Matrix β β ℤ, A.IsSymm →
      ∃ P : Matrix β β ℤ, (P.det : ZMod p) ≠ 0 ∧ (integralCongruence P A).IsDiag
  suffices ∀ n, goal n from this _ le_rfl A hA
  intro n
  induction n with
  | zero =>
    intro β _ _ hb A _
    let : IsEmpty β := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hb)
    exact ⟨1, by simp, Matrix.isDiag_of_subsingleton _⟩
  | succ n ih =>
    intro β _ _ hb A hA
    by_cases h0 : A = 0
    · exact ⟨1, by simp, by simp [h0, integralCongruence]⟩
    have hn : ∃ i j, A i j ≠ 0 := by
      by_contra! h
      exact h0 (Matrix.ext h)
    obtain ⟨i₀, j₀, h₀⟩ := hn
    obtain ⟨a, ha, M, hM, hp⟩ := nonzero_divide_until_primitive (p := p) A i₀ j₀ h₀
    have hMs : M.IsSymm := Matrix.IsSymm.ext fun i j => by
      have e := hA.apply i j
      rw [hM] at e
      exact mul_left_cancel₀ ha e
    obtain ⟨S, hS, i, hi⟩ := primitive_diagonal_pivot two M hMs hp
    let β' := {j : β // j ≠ i}
    let e : (PUnit.{u+1} ⊕ β') ≃ β :=
      (Equiv.sumComm _ _).trans (Equiv.subtypeNeSumPUnit i)
    let T := integralCongruence S M
    let N := T.submatrix e e
    have hT : T.IsSymm := integralCongruence_symm S hMs
    have hN : N.IsSymm := Matrix.IsSymm.ext fun i j => hT.apply (e i) (e j)
    have hNi : (N (.inl PUnit.unit) (.inl PUnit.unit) : ZMod p) ≠ 0 := hi
    obtain ⟨P₁, hP₁, D₁, D₂, hD₂, hh⟩ := block_diagonalize_pivot N hN hNi
    have hcard := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_punit] at hcard
    have hlt : Fintype.card β' ≤ n := by omega
    obtain ⟨R, hR, hRdiag⟩ := ih hlt D₂ hD₂
    obtain ⟨P₂, hP₂, hdiag⟩ := diagonalize_block D₁ D₂ R hR hRdiag
    have hprod : (integralCongruence (P₁ * P₂) N).IsDiag := by
      rw [← integralCongruence_comp, hh]
      exact hdiag
    let U := (P₁ * P₂).submatrix e.symm e.symm
    have hU : (U.det : ZMod p) ≠ 0 := by
      change (((P₁ * P₂).submatrix e.symm e.symm).det : ZMod p) ≠ 0
      rw [Matrix.det_submatrix_equiv_self]
      exact detCast_mul P₁ P₂ hP₁ hP₂
    have hUd : (integralCongruence U T).IsDiag := by
      have hprod' := hprod.submatrix e.symm.injective
      rw [← integralCongruence_submatrix, show N.submatrix e.symm e.symm = T by
        ext i j; simp [N]] at hprod'
      exact hprod'
    refine ⟨S * U, detCast_mul S U hS hU, ?_⟩
    rw [hM, integralCongruence_smul, ← integralCongruence_comp]
    exact hUd.smul _

-- Projection to the positive coordinates is injective on a strictly positive subspace.
omit [DecidableEq α] in
private theorem finrank_le_positive_diagonal {V : Type*} [AddCommGroup V] [Module ℚ V]
    (d : α → ℚ) (F : V →ₗ[ℚ] α → ℚ)
    (hpos : ∀ x : V, x ≠ 0 → 0 < ∑ i, d i * (F x i)^2) :
    Module.finrank ℚ V ≤ Fintype.card {i : α // 0 < d i} := by
  let f : V →ₗ[ℚ] {i : α // 0 < d i} → ℚ :=
    (LinearMap.funLeft ℚ ℚ Subtype.val).comp F
  have hinj : Function.Injective f := by
    apply (LinearMap.ker_eq_bot (f := f)).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra! hz
    have zero := (LinearMap.mem_ker.mp hx : f x = 0)
    have entry (i : α) : d i * (F x i)^2 ≤ 0 := by
      by_cases hi : 0 < d i
      · have z : F x i = 0 := congrFun zero ⟨i, hi⟩
        simp [z]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
    exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => entry i)) (hpos x hz)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- A prime-to-characteristic diagonalization retains at least as many positive coefficients
as the dimension of any strictly positive rational subspace. -/
theorem integral_congruence_diagonal_with_positives
    (two : (2 : ZMod p) ≠ 0) (A : Matrix α α ℤ) (hA : A.IsSymm)
    {V : Type*} [AddCommGroup V] [Module ℚ V] (F : V →ₗ[ℚ] α → ℚ)
    (hpos : ∀ x : V, x ≠ 0 → 0 < F x ⬝ᵥ (A.map (Int.castRingHom ℚ)) *ᵥ F x) :
    ∃ P : Matrix α α ℤ, (P.det : ZMod p) ≠ 0 ∧ (integralCongruence P A).IsDiag ∧
      Module.finrank ℚ V ≤ Fintype.card {i : α // 0 < integralCongruence P A i i} := by
  classical
  obtain ⟨P, hp, hd⟩ := integral_congruence_diagonal two A hA
  refine ⟨P, hp, hd, ?_⟩
  let Q := P.map (Int.castRingHom ℚ)
  let R := A.map (Int.castRingHom ℚ)
  have hp' : P.det ≠ 0 := fun h => hp (by simp [h])
  have qdet : Q.det ≠ 0 := by
    rw [show Q.det = (P.det : ℚ) by exact ((Int.castRingHom ℚ).map_det P).symm]
    exact_mod_cast hp'
  let e := LinearEquiv.ofInjectiveEndo Q.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero qdet)
  let G := e.symm.toLinearMap.comp F
  let D := (integralCongruence P A).map (Int.castRingHom ℚ)
  have heq : D = Qᵀ * R * Q := by
    unfold D Q R integralCongruence
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
  have ddiag : D = Matrix.diagonal D.diag :=
    ((hd.map (map_zero (Int.castRingHom ℚ))).diagonal_diag).symm
  have dpos (x : V) (hx : x ≠ 0) : 0 < ∑ i, D.diag i * (G x i)^2 := by
    have hx' : Q *ᵥ G x = F x := e.apply_symm_apply _
    have eq₁ : G x ⬝ᵥ D *ᵥ G x = F x ⬝ᵥ R *ᵥ F x := by
      rw [heq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
        ← Matrix.mulVec_mulVec, hx', dotProduct_comm]
    have eq₂ : G x ⬝ᵥ D *ᵥ G x = ∑ i, D.diag i * (G x i)^2 := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i hi
      have entry : (D *ᵥ G x) i = D.diag i * G x i :=
        (congrArg (fun M : Matrix α α ℚ => (M *ᵥ G x) i) ddiag).trans
          (Matrix.mulVec_diagonal _ _ _)
      rw [entry]
      ring
    rw [← eq₂, eq₁]
    exact hpos x hx
  have cardEq : Fintype.card {i : α // 0 < D.diag i} =
      Fintype.card {i : α // 0 < integralCongruence P A i i} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight fun i => by
      change (0 : ℚ) < ((integralCongruence P A i i : ℤ) : ℚ) ↔ _
      exact_mod_cast Iff.rfl
  rw [← cardEq]
  exact finrank_le_positive_diagonal _ G dpos

/-- The inverse twist's angular positive directions survive the exterior terms
and every nonnegative contribution from previously inserted divisors. -/
theorem signedFibre_quadratic_positive {k : ℕ} (m : ℕ) (hm : 0 < m) (A B : ℚ)
    (hB : 0 ≤ B) (inequality : (k : ℚ) * B < (m : ℚ) * A)
    (u : Fin k → ℚ) (hu : u ≠ 0) (extra : ℚ) (hextra : 0 ≤ extra) :
    0 < 2 * A * (m : ℚ)^2 * (∑ i, u i ^ 2) -
      2 * B * m * (∑ i, u i)^2 + extra := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hsum : (∑ i, u i) ^ 2 ≤ (k : ℚ) * ∑ i, u i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := u)
  have hne : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨i, hi⟩ := hne
  have hnorm : 0 < ∑ i, u i ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hscale : 0 ≤ 2 * B * m := by positivity
  have le := mul_le_mul_of_nonneg_left hsum hscale
  have mulpos := mul_pos (mul_pos (by positivity : 0 < (2 : ℚ) * m) (sub_pos.mpr inequality)) hnorm
  linarith only [le, mulpos, hextra]

/-- The inverse twist in free angular and exterior coordinates on a signed component.
The eliminated exterior coordinate is minus the sum of all free coordinates. The
matrix `E` accounts for previously inserted effective divisors. -/
def signedComponentInverseMatrix {k m : ℕ} (A B : ℤ)
    (E : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ) :=
  Matrix.diagonal (Sum.elim (fun _ => 2 * A) (fun _ => -(2 * B))) -
    (2 * B) • Matrix.vecMulVec (1 : Fin k ⊕ Fin m → ℤ) 1 + E

private def angularLift (k m : ℕ) : (Fin k → ℚ) →ₗ[ℚ] ((Fin k ⊕ Fin m) → ℚ) where
  toFun v := Sum.elim (fun i => ((m : ℚ) + 1) * v i) (fun _ => -(∑ i, v i))
  map_add' x y := by
    funext i
    cases i <;> simp [mul_add, Finset.sum_add_distrib, add_comm]
  map_smul' c v := by
    funext i
    cases i <;> simp [smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem signedComponentInverseMatrix_symm {k m : ℕ} (A B : ℤ)
    {E : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ} (hE : E.IsSymm) :
    (signedComponentInverseMatrix A B E).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [signedComponentInverseMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, mul_one, hE.apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h]

private theorem signedComponentInverseMatrix_evaluate {k m : ℕ} (A B : ℤ)
    (E : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ) (v : Fin k → ℚ) :
    let x := angularLift k m v
    x ⬝ᵥ (signedComponentInverseMatrix A B E).map (Int.castRingHom ℚ) *ᵥ x =
      2 * (A : ℚ) * ((m + 1 : ℕ) : ℚ)^2 * (∑ i, v i^2) -
        2 * (B : ℚ) * ((m + 1 : ℕ) : ℚ) * (∑ i, v i)^2 +
        x ⬝ᵥ E.map (Int.castRingHom ℚ) *ᵥ x := by
  dsimp only
  let x := angularLift k m v
  let a : Fin k ⊕ Fin m → ℚ := Sum.elim (fun _ => 2 * (A : ℚ)) (fun _ => -(2 * (B : ℚ)))
  have hcast : (signedComponentInverseMatrix A B E).map (Int.castRingHom ℚ) =
      Matrix.diagonal a - (2 * (B : ℚ)) • Matrix.vecMulVec (1 : Fin k ⊕ Fin m → ℚ) 1 +
        E.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [signedComponentInverseMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one, smul_eq_mul,
      Int.coe_castRingHom, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    by_cases h : i = j
    · subst j
      cases i <;> simp [a]
    · simp [h]
  have slot (i : Fin k ⊕ Fin m) : x i =
      Sum.elim (fun i => ((m : ℚ) + 1) * v i) (fun _ => -(∑ i, v i)) i := rfl
  have total : (∑ i, x i) = ∑ i, v i := by
    simp only [Fintype.sum_sum_type, slot, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have diagEval : x ⬝ᵥ Matrix.diagonal a *ᵥ x =
      2 * (A : ℚ) * ((m + 1 : ℕ) : ℚ)^2 * (∑ i, v i^2) -
        2 * (B : ℚ) * m * (∑ i, v i)^2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, slot, a, Sum.elim_inl,
      Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have perSlot (i : Fin k) : (((m : ℚ) + 1) * v i) * (2 * (A : ℚ) * (((m : ℚ) + 1) * v i)) =
        (2 * (A : ℚ) * ((m : ℚ) + 1)^2) * v i^2 := by ring
    simp only [perSlot, ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]
    ring
  have ones (i : Fin k ⊕ Fin m) :
      (Matrix.vecMulVec (1 : Fin k ⊕ Fin m → ℚ) 1 *ᵥ x) i = ∑ j, x j := by
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  have rankOneEval : x ⬝ᵥ Matrix.vecMulVec (1 : Fin k ⊕ Fin m → ℚ) 1 *ᵥ x =
      (∑ i, v i)^2 := by
    simp only [dotProduct, ones, ← Finset.sum_mul, total, pow_two]
  change x ⬝ᵥ (signedComponentInverseMatrix A B E).map (Int.castRingHom ℚ) *ᵥ x = _
  rw [hcast, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, diagEval, rankOneEval]
  push_cast
  ring

/-- The signed component has a prime-to-characteristic diagonalization with at least `k`
positive inverse-twist degrees. The integer matrix of any nonnegative quadratic correction
from the earlier components may be added before diagonalization. -/
theorem signedComponent_inverse_diagonal {k m : ℕ} (two : (2 : ZMod p) ≠ 0)
    (A B : ℤ) (hB : 0 ≤ B) (bound : (k : ℤ) * B < ((m : ℤ) + 1) * A)
    (E : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ) (hE : E.IsSymm)
    (nonnegative : ∀ x : Fin k ⊕ Fin m → ℚ, 0 ≤ x ⬝ᵥ E.map (Int.castRingHom ℚ) *ᵥ x) :
    ∃ P : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ,
      (P.det : ZMod p) ≠ 0 ∧ (integralCongruence P (signedComponentInverseMatrix A B E)).IsDiag ∧
        k ≤ Fintype.card {i // 0 < integralCongruence P (signedComponentInverseMatrix A B E) i i} := by
  have hpositivity (v : Fin k → ℚ) (hv : v ≠ 0) :
      let x := angularLift k m v
      0 < x ⬝ᵥ (signedComponentInverseMatrix A B E).map (Int.castRingHom ℚ) *ᵥ x := by
    dsimp only
    rw [signedComponentInverseMatrix_evaluate]
    exact signedFibre_quadratic_positive (m+1) (Nat.succ_pos m) (A : ℚ) (B : ℚ)
      (by exact_mod_cast hB) (by exact_mod_cast bound) v hv _ (nonnegative _)
  obtain ⟨P, hp, hd, hc⟩ := integral_congruence_diagonal_with_positives two
    (signedComponentInverseMatrix A B E) (signedComponentInverseMatrix_symm A B hE)
    (angularLift k m) hpositivity
  exact ⟨P, hp, hd, by simpa using hc⟩

section Picard

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G]

/-- The weighted Gram matrix of a collection of signed linear rows. -/
def weightedGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : Matrix ι α ℤ) (weight : ι → ℤ) : Matrix α α ℤ :=
  rowsᵀ * Matrix.diagonal weight * rows

omit [Fintype α] [DecidableEq α] in
private theorem weightedGram_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : Matrix ι α ℤ) (weight : ι → ℤ) (i j : α) :
    weightedGram rows weight i j = ∑ t, weight t * rows t i * rows t j := by
  unfold weightedGram
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.transpose_apply, Matrix.diagonal_mul]
  ring

omit [Fintype α] [DecidableEq α] in
theorem weightedGram_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : Matrix ι α ℤ) (weights : ι → ℤ) : (weightedGram rows weights).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp_rw [weightedGram_apply]
    apply Finset.sum_congr rfl
    intro t _
    ring

omit [DecidableEq α] in
/-- Every nonnegative weighted sum of squares is a nonnegative quadratic correction. -/
theorem weightedGram_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : Matrix ι α ℤ) (weights : ι → ℤ) (hw : ∀ i, 0 ≤ weights i) (v : α → ℚ) :
    0 ≤ v ⬝ᵥ (weightedGram rows weights).map (Int.castRingHom ℚ) *ᵥ v := by
  let M := rows.map (Int.castRingHom ℚ)
  let w : ι → ℚ := fun i => weights i
  have heq : (weightedGram rows weights).map (Int.castRingHom ℚ) = Mᵀ * Matrix.diagonal w * M := by
    unfold weightedGram M
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, Matrix.diagonal_map (map_zero _)]
    rfl
  rw [heq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_comm]
  unfold dotProduct
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_comm ((M *ᵥ v) i) (w i), mul_assoc]
  exact mul_nonneg (by change (0 : ℚ) ≤ ((weights i : ℤ) : ℚ); exact_mod_cast hw i)
    (mul_self_nonneg _)

omit [DecidableEq α] in
/-- Substituting an integral matrix in the rows acts by congruence on their Gram matrix. -/
theorem weightedGram_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : Matrix ι α ℤ) (weight : ι → ℤ) (P : Matrix α α ℤ) :
    weightedGram (rows * P) weight = integralCongruence P (weightedGram rows weight) := by
  simp [weightedGram, integralCongruence, transpose_mul, Matrix.mul_assoc]

omit [DecidableEq α] in
/-- Once the quadratic Gram matrix is diagonal, all affine-row Picard classes separate by
coordinate. The additional summands in each coordinate are differences of translated
coordinate classes. This identity is exact even in a Picard group with torsion. -/
theorem cube_weighted_affine_gram_diagonal {Q : M → G} (cube : PullbackCube Q)
    (symmetric : ∀ x, Q (-x) = Q x) [LinearOrder α]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (rows : Matrix ι α ℤ) (weight : ι → ℤ)
    (x : α → M) (c : ι → M) (constant : ∀ t, Q (c t) = 0)
    (hdiag : (weightedGram rows weight).IsDiag) :
    (∑ t, weight t • Q ((∑ i, rows t i • x i) + c t)) =
      ∑ i, ((weightedGram rows weight i i) • Q (x i) +
        ∑ t, (weight t * rows t i) • (Q (x i + c t) - Q (x i))) := by
  let cross (i j : α) := Q (x i + x j) - Q (x i) - Q (x j)
  have powers : (∑ t, ∑ i, (weight t * (rows t i)^2) • Q (x i)) =
      ∑ i, (weightedGram rows weight i i) • Q (x i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [weightedGram_apply, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro t _
    rw [pow_two, mul_assoc]
  have offdiag :
      (∑ t, ∑ i, ∑ j, weight t • (if i < j then (rows t i * rows t j) • cross i j else 0)) =
      0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i < j
    · simp only [ite_eq_left hij, smul_smul]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_smul, ← weightedGram_apply, hdiag hij.ne, zero_smul]
    · simp [hij]
  have homogenous : (∑ t, weight t • Q (∑ i, rows t i • x i)) =
      ∑ i, (weightedGram rows weight i i) • Q (x i) := by
    simp_rw [cube_weighted_sum cube symmetric x, smul_add, Finset.smul_sum, smul_smul,
      Finset.sum_add_distrib]
    change (∑ t, ∑ i, (weight t * (rows t i)^2) • Q (x i)) +
      (∑ t, ∑ i, ∑ j, weight t • (if i < j then (rows t i * rows t j) • cross i j else 0)) =
      _
    rw [powers, offdiag, add_zero]
  simp_rw [cube_weighted_translate cube x _ _ _ (constant _), smul_add, Finset.smul_sum,
    smul_smul, Finset.sum_add_distrib]
  rw [homogenous, Finset.sum_comm (f := fun t i => (weight t * rows t i) •
    (Q (x i + c t) - Q (x i))), ← Finset.sum_add_distrib]

omit [DecidableEq α] in
/-- Lift the separated classes to classes on the elliptic-curve factors.
The degree-one origin class and its translates give precisely the diagonal
degrees, since each translated-class difference has degree zero. -/
theorem cube_weighted_affine_gram_externalFactors {Q : M → G} (cube : PullbackCube Q)
    (symmetric : ∀ x, Q (-x) = Q x) [LinearOrder α]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (rows : Matrix ι α ℤ) (weight : ι → ℤ)
    (x : α → M) (c : ι → M) (constant : ∀ t, Q (c t) = 0)
    (hdiag : (weightedGram rows weight).IsDiag)
    {Pic : Type*} [AddCommGroup Pic] (degree : Pic →+ ℤ) (pullback : α → Pic →+ G)
    (origin : Pic) (degreeOrigin : degree origin = 1)
    (translate : α → ι → Pic) (degreeTranslate : ∀ i t, degree (translate i t) = 1)
    (originPull : ∀ i, Q (x i) = pullback i origin)
    (translatePull : ∀ i t, Q (x i + c t) = pullback i (translate i t)) :
    ∃ factors : α → Pic,
      (∑ t, weight t • Q ((∑ i, rows t i • x i) + c t)) =
        (∑ i, pullback i (factors i)) ∧
      ∀ i, degree (factors i) = weightedGram rows weight i i := by
  let factors (i : α) := (weightedGram rows weight i i) • origin +
      ∑ t, (weight t * rows t i) • (translate i t - origin)
  refine ⟨factors, ?_, ?_⟩
  · rw [cube_weighted_affine_gram_diagonal cube symmetric rows weight x c constant hdiag]
    apply Finset.sum_congr rfl
    intro i _
    simp only [factors, map_add, map_zsmul, map_sum, map_sub, originPull, translatePull]
  · intro i
    simp only [factors, map_add, map_zsmul, map_sum, map_sub, degreeOrigin, degreeTranslate,
      sub_self, smul_zero, Finset.sum_const_zero, add_zero, zsmul_eq_mul, mul_one]
    rfl

/-- The angular and exterior projections, together with the one eliminated
exterior coordinate. The row indexed by `none` is minus the sum. -/
def signedComponentCoordinateRows (k m : ℕ) :
    Matrix (Option (Fin k ⊕ Fin m)) (Fin k ⊕ Fin m) ℤ :=
  Matrix.of fun row j => row.elim (-1) (fun i => if i = j then 1 else 0)

/-- Multiplicities in the inverse angular and exterior twists. -/
@[expose] def signedComponentCoordinateWeights (k m : ℕ) (A B : ℤ) : Option (Fin k ⊕ Fin m) → ℤ :=
  fun row => row.elim (-(2 * B)) (Sum.elim (fun _ => 2 * A) (fun _ => -(2 * B)))

/-- The component matrix is the Gram matrix of its coordinate rows plus the
weighted Gram matrix of the preceding signed-divisor rows. -/
theorem signedComponentInverseMatrix_gram {k m : ℕ} (A B : ℤ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : Matrix ι (Fin k ⊕ Fin m) ℤ) (weights : ι → ℤ) :
    signedComponentInverseMatrix A B (weightedGram prior weights) =
      weightedGram (Matrix.of (Sum.elim (signedComponentCoordinateRows k m) prior))
        (Sum.elim (signedComponentCoordinateWeights k m A B) weights) := by
  let coeff : Fin k ⊕ Fin m → ℤ := Sum.elim (fun _ => 2 * A) (fun _ => -(2 * B))
  ext i j
  rw [weightedGram_apply, Fintype.sum_sum_type, Fintype.sum_option]
  change ((Matrix.diagonal coeff - (2 * B) • Matrix.vecMulVec (1 : Fin k ⊕ Fin m → ℤ) 1
      : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ) i j + weightedGram prior weights i j) =
      (((-(2 * B)) * (-1)) * (-1) +
        ∑ r, coeff r * (if r = i then 1 else 0) * (if r = j then 1 else 0)) +
          ∑ t, weights t * prior t i * prior t j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one,
    smul_eq_mul, weightedGram_apply]
  have hsum : (∑ r, coeff r * (if r = i then 1 else 0) * (if r = j then 1 else 0)) =
      Matrix.diagonal coeff i j := by
    by_cases e : i = j
    · subst j
      simp [mul_ite]
    · simp [e, Ne.symm e]
  rw [hsum]
  ring

omit [Fintype α] [DecidableEq α] in
private theorem weightedGram_reindex_columns {β : Type*} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : α ≃ β) (rows : Matrix ι α ℤ) (w : ι → ℤ) :
    weightedGram (rows.submatrix id e.symm) w = (weightedGram rows w).reindex e e := by
  ext i j
  simp only [weightedGram_apply, Matrix.reindex_apply, Matrix.submatrix_apply, id_eq]

omit [Fintype α] [DecidableEq α] in
private theorem weightedGram_neg_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : Matrix ι α ℤ) (w : ι → ℤ) : weightedGram rows (-w) = -weightedGram rows w := by
  ext i j
  simp only [weightedGram_apply, Pi.neg_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- The affine row coefficients after identifying the two coordinate blocks with `Fin (k + m)`. -/
def signedComponentRowsFin {k m : ℕ} {ι : Type*} (prior : Matrix ι (Fin k ⊕ Fin m) ℤ) :
    Matrix (Option (Fin k ⊕ Fin m) ⊕ ι) (Fin (k + m)) ℤ :=
  (Matrix.of (Sum.elim (signedComponentCoordinateRows k m) prior)).submatrix id
    (finSumFinEquiv : (Fin k ⊕ Fin m) ≃ Fin (k+m)).symm

@[simp]
theorem signedComponentRowsFin_head {k m : ℕ} {ι : Type*} (prior : Matrix ι (Fin k ⊕ Fin m) ℤ) :
    signedComponentRowsFin prior (Sum.inl none) = (fun _ => -1) := by
  unfold signedComponentRowsFin signedComponentCoordinateRows
  rfl

@[simp]
theorem signedComponentRowsFin_tail {k m : ℕ} {ι : Type*} (prior : Matrix ι (Fin k ⊕ Fin m) ℤ)
    (i : Fin k ⊕ Fin m) :
    signedComponentRowsFin prior (Sum.inl (some i)) =
      fun j => if i = (finSumFinEquiv : (Fin k ⊕ Fin m) ≃ Fin (k+m)).symm j then 1 else 0 := by
  unfold signedComponentRowsFin signedComponentCoordinateRows
  rfl

@[simp]
theorem signedComponentRowsFin_prior {k m : ℕ} {ι : Type*} (prior : Matrix ι (Fin k ⊕ Fin m) ℤ)
    (t : ι) :
    signedComponentRowsFin prior (Sum.inr t) =
      fun j => prior t ((finSumFinEquiv : (Fin k ⊕ Fin m) ≃ Fin (k+m)).symm j) := by
  unfold signedComponentRowsFin
  rfl

/-- The signed-component twist has a prime-to-characteristic diagonalization
with at least `k` strictly negative factor degrees in the power coordinate convention. -/
theorem signedComponent_diagonal_negative_fin {k m : ℕ} (two : (2 : ZMod p) ≠ 0)
    (A B : ℤ) (hB : 0 ≤ B) (bound : (k : ℤ) * B < ((m : ℤ) + 1) * A)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (prior : Matrix ι (Fin k ⊕ Fin m) ℤ)
    (weights : ι → ℤ) (nonnegative : ∀ t, 0 ≤ weights t) :
    let w := -Sum.elim (signedComponentCoordinateWeights k m A B) weights
    ∃ P : Matrix (Fin (k+m)) (Fin (k+m)) ℤ,
      (P.det : ZMod p) ≠ 0 ∧ (weightedGram (signedComponentRowsFin prior * P) w).IsDiag ∧
        k ≤ Fintype.card {i // weightedGram (signedComponentRowsFin prior * P) w i i < 0} := by
  classical
  let e := (finSumFinEquiv : (Fin k ⊕ Fin m) ≃ Fin (k+m))
  let rows := Matrix.of (Sum.elim (signedComponentCoordinateRows k m) prior)
  let w := Sum.elim (signedComponentCoordinateWeights k m A B) weights
  let E := weightedGram prior weights
  obtain ⟨P, detP, diag, card⟩ := signedComponent_inverse_diagonal two A B hB bound E
    (weightedGram_isSymm prior weights) (weightedGram_nonnegative prior weights nonnegative)
  let D := integralCongruence P (signedComponentInverseMatrix A B E)
  have hr : weightedGram (signedComponentRowsFin prior * P.reindex e e) (-w) = -D.reindex e e := by
    rw [weightedGram_neg_weights]
    congr 1
    change weightedGram (rows.submatrix id e.symm * P.submatrix e.symm e.symm) w = _
    rw [Matrix.submatrix_mul_equiv, weightedGram_reindex_columns, weightedGram_mul,
      ← signedComponentInverseMatrix_gram]
  change ∃ P' : Matrix (Fin (k+m)) (Fin (k+m)) ℤ, _
  refine ⟨P.reindex e e, ?_, ?_, ?_⟩
  · rw [Matrix.det_reindex_self]
    exact detP
  · rw [hr]
    intro i j hij
    change -D (e.symm i) (e.symm j) = 0
    exact neg_eq_zero.mpr (diag (fun h => hij (e.symm.injective h)))
  · rw [hr]
    refine card.trans (le_of_eq (Fintype.card_congr ?_))
    exact e.subtypeEquiv fun i => by
      change (0 < D i i) ↔ -D (e.symm (e i)) (e.symm (e i)) < 0
      rw [Equiv.symm_apply_apply, neg_lt_zero]

end Picard

end SemaevGeometry
