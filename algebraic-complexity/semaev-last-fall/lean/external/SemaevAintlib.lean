import HasseWeil.HasseBound
import HasseWeil.HasseBound.WeilPairing.TorsionCardEll
import SemaevRectangularSlice

/-! Discharge the sampling and specialization hypotheses with AINTLIB.

Run `scripts/check-aintlib.sh` at the default pin, or `scripts/check-aintlib-stacks.sh`
at the Stacks geometry pin.
-/

namespace SemaevLastFall

open WeierstrassCurve

/-- Hasse’s bound stated with the cardinality used by the sampling theorem. -/
theorem aintHasseBase {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : Affine F) [W.IsElliptic] :
    |(Nat.card W.Point : ℝ) - ((Fintype.card F : ℝ) + 1)| ≤
      2 * Real.sqrt (Fintype.card F) := by
  let coords : W.Point → Option (F × F)
    | .zero => none
    | .some x y _ => some (x, y)
  let : Finite W.Point := Finite.of_injective coords (by
    intro P Q h
    cases P <;> cases Q <;> simp_all [coords])
  let : Fintype W.Point := Fintype.ofFinite _
  have h := HasseWeil.WeilPairing.hasse_bound W
  simpa only [HasseWeil.pointCount, Nat.card_eq_fintype_card, sub_add_eq_sub_sub] using h

noncomputable local instance {F : Type*} [Field F] : DecidableEq (AlgebraicClosure F) := Classical.decEq _

/-- The solution-projection bound on the original unordered sampling law. -/
theorem recursiveSemaevProjectionTailAint {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : Affine F) [W.IsElliptic] (n C : ℕ) (hr : 7 ≤ n + 1) (hC : C ≤ n + 1)
    (density : paperGridSize (n + 1) ^ (n + 1) ≤ C * (n + 1).factorial * Fintype.card F)
    (odd : Odd (Nat.card W.Point)) :
    uniformProbability (fun draw : UnorderedSample F (paperGridSize (n + 1)) =>
      (n + 1) ^ 4 ≤ (solutionProjection draw.2.val (recursiveSemaevAt n W draw.1)).card)
        ≤ 12 * (C : ℚ) / ((n + 1 : ℕ) : ℚ) ^ 3 := by
  let : (Affine.baseChange W (AlgebraicClosure F)).IsElliptic :=
    inferInstanceAs ((W.map (algebraMap F (AlgebraicClosure F))).IsElliptic)
  exact recursiveSemaevProjectionTail_unordered_of_hasse (K := AlgebraicClosure F) W n C hr hC density
    odd (aintHasseBase W)

/-- The geometric kernel of prime-to-characteristic integer multiplication
on the elliptic curve has the square cardinality. -/
theorem aintIntegerMultiplicationKernel_card {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    (W : Affine K) [W.IsElliptic] (m : ℤ) (hmK : (m : K) ≠ 0) :
    Nat.card {P : W.Point // m • P = 0} = m.natAbs ^ 2 := by
  classical
  let e : HasseWeil.torsionSubgroup W m ≃ {P : W.Point // m • P = 0} :=
    Equiv.subtypeEquivProp (funext fun P => propext (HasseWeil.mem_torsionSubgroup W m P))
  have h := HasseWeil.WeilPairing.TorsionGeometric.card_torsion_ell W m hmK
  rw [Nat.card_congr e] at h
  simpa only [Int.natAbs_natCast, Int.natAbs_pow] using congrArg Int.natAbs h

/-- Each fibre of multiplication by an integer prime to the characteristic is finite. -/
theorem aintIntegerMultiplicationFibre {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    (W : Affine K) [W.IsElliptic] (m : ℤ) (hmK : (m : K) ≠ 0) (T : W.Point) :
    {P : W.Point | m • P = T}.Finite ∧ Nat.card {P : W.Point // m • P = T} ≤ m.natAbs ^ 2 := by
  classical
  have hcard := aintIntegerMultiplicationKernel_card W m hmK
  have hm : m ≠ 0 := fun h => hmK (by simp [h])
  have hp : 0 < m.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hm) _
  let : Finite {P : W.Point // m • P = 0} := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne')
  refine ⟨?_, (integerMultiplicationFibreCount m T).trans_eq hcard⟩
  by_cases hT : Nonempty {P : W.Point // m • P = T}
  · obtain ⟨x₀⟩ := hT
    let shift (P : {P : W.Point // m • P = T}) : {P : W.Point // m • P = 0} :=
      ⟨P.val - x₀.val, by rw [zsmul_sub, P.property, x₀.property, sub_self]⟩
    let : Finite ↥({P : W.Point | m • P = T} : Set W.Point) :=
      Finite.of_injective shift fun P Q h =>
        Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))
    exact Set.toFinite _
  · let : IsEmpty ↥({P : W.Point | m • P = T} : Set W.Point) := not_nonempty_iff.mp hT
    exact Set.toFinite _

/-- Uniform size bound on the fibres used to avoid bounded integer relations. -/
theorem aintBoundedIntegerMultiplicationFibre {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    {p bound : ℕ} [CharP K p] (hbound : bound < p) (W : Affine K) [W.IsElliptic]
    (m : ℤ) (hm : m ≠ 0) (hsmall : m.natAbs ≤ bound) (T : W.Point) :
    {P : W.Point | m • P = T}.Finite ∧ Nat.card {P : W.Point // m • P = T} ≤ bound ^ 2 := by
  have hmK : (m : K) ≠ 0 := by
    intro hz
    have hd := (CharP.intCast_eq_zero_iff K p m).mp hz
    have hn : p ∣ m.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    exact (not_le_of_gt (hsmall.trans_lt hbound)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hn)
  obtain ⟨hf, hc⟩ := aintIntegerMultiplicationFibre W m hmK T
  exact ⟨hf, hc.trans (Nat.pow_le_pow_left hsmall _)⟩

/-- The prime-field lower bound on the original law, conditional on rectangular injectivity. -/
theorem paperSemaevLowerBound_failure_le_prime_of_rectangularInjectivity {p : ℕ} [Fact p.Prime]
    (W : Affine (ZMod p)) [W.IsElliptic] {m C : ℕ} (large : 96 ≤ m + 2) (hC : C ≤ m + 2)
    (density : paperGridSize (m + 2) ^ (m + 2) ≤ C * (m + 2).factorial * p)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    (odd : Odd (Nat.card W.Point)) (rectangle : PaperRectangularInjectivity W (m + 1)) :
    uniformProbability (fun draw : UnorderedSample (ZMod p) (paperGridSize (m + 2)) =>
      lastFallDegree (sharedGridSystem draw.2.val (recursiveSemaevAt (m + 1) W draw.1)) <
        paperLowerCap (m + 2)) ≤ (2 + 12 * (C : ℚ)) / ((m + 2 : ℕ) : ℚ) ^ 3 := by
  let : (Affine.baseChange W (AlgebraicClosure (ZMod p))).IsElliptic :=
    inferInstanceAs ((W.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).IsElliptic)
  obtain ⟨_, _, hsize, _⟩ := paperDensityGuards p (m + 2) C (by omega) hC density
  have hrSq : m + 2 ≤ (m + 2) ^ 2 := by
    simpa only [pow_two] using Nat.le_mul_self (m + 2)
  have hsize' : 2 * (m + 2) < p := by omega
  have castNonzero (j : ℕ) (positive : 0 < j) (small : j < p) :
      (j : AlgebraicClosure (ZMod p)) ≠ 0 := fun h =>
    (not_le_of_gt small) (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff _ p j).mp h))
  have coefficientTest := paperCoefficientTest_of_rectangularInjectivity W (m + 1) (by omega) rectangle
  refine paperSemaevLowerBound_failure_le_of_coefficientTest
    (K := AlgebraicClosure (ZMod p)) W large hC (by simpa only [ZMod.card] using density)
    ?_ ?_ ?_ ?_ (castNonzero (m + 2) (by omega) (by omega)) ?_ odd
    (aintHasseBase W) coefficientTest
  · simp [Affine.baseChange, WeierstrassCurve.baseChange, short₁]
  · simp [Affine.baseChange, WeierstrassCurve.baseChange, short₂]
  · simp [Affine.baseChange, WeierstrassCurve.baseChange, short₃]
  · exact_mod_cast castNonzero 2 (by decide) (by omega)
  · intro k hk hsmall T
    exact (aintBoundedIntegerMultiplicationFibre hsize'
      (Affine.baseChange W (AlgebraicClosure (ZMod p))) k hk hsmall T).1

end SemaevLastFall

#print axioms SemaevLastFall.aintHasseBase
#print axioms SemaevLastFall.recursiveSemaevProjectionTailAint
#print axioms SemaevLastFall.aintIntegerMultiplicationKernel_card
#print axioms SemaevLastFall.aintIntegerMultiplicationFibre
#print axioms SemaevLastFall.aintBoundedIntegerMultiplicationFibre
#print axioms SemaevLastFall.paperSemaevLowerBound_failure_le_prime_of_rectangularInjectivity
