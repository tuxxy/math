module

public import SemaevGenericSpecialization
import Mathlib.Tactic.Abel

/-!
# Simultaneous determinant specialization

Blocks are chosen successively, avoiding the finite exception sets for
both rank and the bounded signed-sum relations at every step.
-/

@[expose] public section

namespace SemaevLastFall

noncomputable section

private abbrev freeCount (s m : ℕ) : ℕ → ℕ
  | 0 => s
  | n + 1 => freeCount s m n + (m + 1)

private def freeParameters {X : Type*} {s m : ℕ} (base : Fin s → X) :
    (n : ℕ) → (Fin n → Fin (m + 1) → X) → Fin (freeCount s m n) → X
  | 0, _ => base
  | n + 1, blocks => Fin.append (freeParameters base n (blocks ∘ Fin.succ)) (blocks 0)

private def baseParameter {s m : ℕ} (i : Fin s) : (n : ℕ) → Fin (freeCount s m n)
  | 0 => i
  | n + 1 => Fin.castAdd (m + 1) (baseParameter i n)

private theorem freeParameters_base {X : Type*} {s m n : ℕ} (base : Fin s → X)
    (free : Fin n → Fin (m + 1) → X) (i : Fin s) :
    freeParameters base n free (baseParameter (m := m) i n) = base i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [freeParameters, baseParameter, Fin.append_left]
    exact ih _

private theorem freeParameters_zero {s m n : ℕ} (base : Fin s → ℤ)
    (free : Fin n → Fin (m + 1) → ℤ) (zero : freeParameters base n free = 0) :
    base = 0 ∧ free = 0 := by
  classical
  induction n with
  | zero =>
    exact ⟨zero, funext fun i => i.elim0⟩
  | succ n ih =>
    have prior : freeParameters base n (free ∘ Fin.succ) = 0 := by
      funext i
      change freeParameters base n (free ∘ Fin.succ) i = (0 : ℤ)
      have h := congrFun zero (Fin.castAdd (m+1) i)
      change freeParameters base (n+1) free (Fin.castAdd (m+1) i) = (0 : ℤ) at h
      simpa only [freeParameters, Fin.append_left] using h
    obtain ⟨baseZero, priorZero⟩ := ih _ prior
    refine ⟨baseZero, ?_⟩
    funext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · change free 0 j = (0 : ℤ)
      have h := congrFun zero (Fin.natAdd (freeCount s m n) j)
      change freeParameters base (n+1) free (Fin.natAdd (freeCount s m n) j) = (0 : ℤ) at h
      simpa only [freeParameters, Fin.append_right] using h
    · exact congrFun (congrFun priorZero k) j

private theorem freeParameters_bound {s m n bound : ℕ} (base : Fin s → ℤ)
    (free : Fin n → Fin (m+1) → ℤ) (hb : ∀ i, (base i).natAbs ≤ bound)
    (hf : ∀ i j, (free i j).natAbs ≤ bound) :
    ∀ i, (freeParameters base n free i).natAbs ≤ bound := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    intro i
    refine Fin.addCases (motive := fun i => (freeParameters base (n+1) free i).natAbs ≤ bound)
      (fun j => ?_) (fun j => ?_) i
    · simpa only [freeParameters, Fin.append_left] using ih (free ∘ Fin.succ) (fun k l => hf k.succ l) j
    · simpa only [freeParameters, Fin.append_right] using hf 0 j

private theorem freeParameters_sum {G : Type*} [AddCommGroup G] {s m n : ℕ}
    (base : Fin s → G) (blocks : Fin n → Fin (m + 1) → G)
    (baseCoeffs : Fin s → ℤ) (blockCoeffs : Fin n → Fin (m + 1) → ℤ) :
    (∑ i, freeParameters baseCoeffs n blockCoeffs i • freeParameters base n blocks i) =
      (∑ i, baseCoeffs i • base i) + ∑ b, ∑ j, blockCoeffs b j • blocks b j := by
  induction n with
  | zero => simp [freeParameters]
  | succ n ih =>
    simp only [freeParameters, Fin.sum_univ_add (a := freeCount s m n), Fin.append_left, Fin.append_right]
    rw [ih, Fin.sum_univ_succ (fun b : Fin (n+1) => ∑ j, blockCoeffs b j • blocks b j)]
    simp only [Function.comp_apply]
    abel

private def completedBlock {G : Type*} [AddCommGroup G] {m : ℕ}
    (T : G) (free : Fin (m + 1) → G) : Fin (m + 2) → G :=
  Fin.lastCases (T - ∑ j, free j) free

set_option maxHeartbeats 1200000 in
open scoped Classical in
private theorem exists_independentPowerSumBlocks (K : Type*) [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (a1 : W.a₁ = 0) (a2 : W.a₂ = 0) (a3 : W.a₃ = 0) (two : (2 : K) ≠ 0)
    {m s bound : ℕ} (base : Fin s → W.Point) (target : Fin s)
    (boundPos : 0 < bound) (indep : BoundedRelationIndependent bound base)
    (fibre : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ bound → ∀ g : W.Point, {x : W.Point | k • x = g}.Finite)
    (arity : ((m + 2 : ℕ) : K) ≠ 0) (n : ℕ) :
    ∃ free : Fin n → Fin (m+1) → W.Point,
      BoundedRelationIndependent bound (freeParameters base n free) ∧
      (∀ b j, (completedBlock (base target) (free b) j).xRep 1 = 1) ∧
      (Matrix.of (fun b k : Fin n => ∑ j, (completedBlock (base target) (free b) j).xRep 0 ^ k.val)).det ≠ 0 := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, indep, fun b => b.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨free, strong, affine, determinant⟩ := ih
    let old : Matrix (Fin n) (Fin (n+1)) K :=
      fun i k => ∑ j, (completedBlock (base target) (free i) j).xRep 0 ^ k.val
    have previous : (old.submatrix id Fin.castSucc).det ≠ 0 := determinant
    obtain ⟨new, extended, valid, rank⟩ := exists_genericFixedSumBlock W a1 a2 a3 two
      (freeParameters base n free) (baseParameter target n) boundPos strong fibre arity old previous
    have targetEq : freeParameters base n free (baseParameter (m := m) target n) = base target :=
      freeParameters_base base free target
    rw [targetEq] at valid rank
    let all : Fin (n+1) → Fin (m+1) → W.Point := Fin.cons new free
    have paramEq : freeParameters base (n+1) all =
        Fin.append (freeParameters base n free) new := by
      simp [all, freeParameters, Function.comp_def]
    refine ⟨all, paramEq ▸ extended, ?_, ?_⟩
    · intro b
      exact Fin.cases (motive := fun b => ∀ j, (completedBlock (base target) (all b) j).xRep 1 = 1)
        (by simpa [all, completedBlock] using valid) (fun i => by simpa [all] using affine i) b
    · let M : Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of (fun b k =>
          ∑ j, (completedBlock (base target) (all b) j).xRep 0 ^ k.val)
      let Q : Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of (Fin.cons (fun k : Fin (n+1) =>
          ∑ j, (completedBlock (base target) new j).xRep 0 ^ k.val) (fun i k => old i k))
      have matrices : M = Q := by
        ext b k
        exact Fin.cases (motive := fun b => M b k = Q b k)
          (by simp [M, Q, all]) (fun i => by simp [M, Q, old, all]) b
      change M.det ≠ 0
      rw [matrices]
      exact rank

private theorem fixedSumIndependent_of_freeParameters {G : Type*} [AddCommGroup G]
    {s m n bound : ℕ} (base : Fin (s+1) → G) (free : Fin n → Fin (m+1) → G)
    (independent : BoundedRelationIndependent bound (freeParameters base n free)) :
    FixedSumParametersIndependent bound (base 0) free (base ∘ Fin.succ) := by
  classical
  intro t a c ht ha hc zero
  let bc : Fin (s+1) → ℤ := Fin.cons t c
  have bcBound (i : Fin (s+1)) : (bc i).natAbs ≤ bound := by
    exact Fin.cases (motive := fun i => (bc i).natAbs ≤ bound) (by simpa [bc] using ht)
      (fun j => by simpa [bc] using hc j) i
  have vanish : (∑ i, freeParameters bc n a i • freeParameters base n free i) = 0 := by
    rw [freeParameters_sum, Fin.sum_univ_succ (fun i : Fin (s+1) => bc i • base i)]
    simpa only [bc, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, add_right_comm] using zero
  obtain ⟨baseZero, freeZero⟩ := freeParameters_zero bc a
    (independent _ (freeParameters_bound bc a bcBound ha) vanish)
  refine ⟨?_, fun i j => congrFun (congrFun freeZero i) j, ?_⟩
  · simpa only [bc, Fin.cons_zero, Pi.zero_apply] using congrFun baseZero (0 : Fin (s+1))
  · intro j
    simpa only [bc, Fin.cons_succ, Pi.zero_apply] using congrFun baseZero j.succ

private theorem exists_boundedIndependent_points {G : Type*} [AddCommGroup G] [Infinite G] (bound n : ℕ)
    (fibre : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ bound → ∀ g : G, {x : G | k • x = g}.Finite) :
    ∃ points : Fin n → G, BoundedRelationIndependent bound points := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun _ _ _ => funext fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨points, independent⟩ := ih
    obtain ⟨x, _, nextIndependent⟩ := exists_independent_snoc_avoiding_finite points independent fibre ∅ Set.finite_empty
    exact ⟨Fin.snoc points x, nextIndependent⟩

open scoped Classical in
/-- A single specialization simultaneously gives an invertible power-sum
matrix and all the bounded signed-relation exclusions. The only external
input is finiteness of the indicated multiplication fibres. -/
theorem exists_simultaneousSemaevBlocks {K : Type*} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (a1 : W.a₁ = 0) (a2 : W.a₂ = 0) (a3 : W.a₃ = 0) (two : (2 : K) ≠ 0)
    (m n s : ℕ) (arity : ((m + 2 : ℕ) : K) ≠ 0)
    (fibre : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ 2*(m+2) → ∀ g : W.Point, {x : W.Point | k • x = g}.Finite) :
    ∃ (T : W.Point) (free : Fin n → Fin (m+1) → W.Point) (reserve : Fin s → W.Point),
      T.xRep 1 = 1 ∧ FixedSumParametersIndependent (2*(m+2)) T free reserve ∧
      (∀ l, (pointOfLabel T free reserve l).xRep 1 = 1) ∧
      (Matrix.of (fun b k : Fin n => ∑ j : Fin (m+2),
        (pointOfLabel T free reserve (.inl (b,j))).xRep 0 ^ k.val)).det ≠ 0 := by
  classical
  let _ : Infinite W.Point := Infinite.of_surjective (fun P : W.Point => P.xRep 0) (by
    intro x
    obtain ⟨P, hp⟩ := pointAbscissaSurjective (W := W) (some x)
    have pair := congrArg semaevProjectivePair hp
    rw [semaevProjectivePair_abscissa] at pair
    exact ⟨P, congrArg Prod.fst pair⟩)
  obtain ⟨base, ib⟩ := exists_boundedIndependent_points (G := W.Point) (2*(m+2)) (s+1) fibre
  obtain ⟨free, ig, blocksAffine, rank⟩ := exists_independentPowerSumBlocks K W a1 a2 a3 two
    (m := m) base 0 (by positivity) ib fibre arity n
  have affine (i : Fin (s+1)) : (base i).xRep 1 = 1 := by
    have nz := ib.ne_zero (by positivity) i
    cases h : base i with
    | zero => exact (nz h).elim
    | some => rfl
  refine ⟨base 0, free, base ∘ Fin.succ, affine 0, fixedSumIndependent_of_freeParameters base free ig, ?_, rank⟩
  rintro (⟨b,j⟩ | r)
  · exact blocksAffine b j
  · exact affine r.succ

end

end SemaevLastFall
