module

public import SemaevStencilProbability

/-!
# Main lower bound conditional on the coefficient test

The stencil event implies exclusion of the projection witness. We then
transfer the finite failure estimate to the paper's unordered grid law.
-/

@[expose] public section

namespace SemaevLastFall

open MvPolynomial

noncomputable section

universe u

variable {F K : Type u} [Field F] [Field K] [Fintype F] [DecidableEq F]

omit [Fintype F] in
private theorem tensorStencilGood_excludes_projection {n : ℕ}
    (large : 32 ≤ n+1) (W : WeierstrassCurve.Affine F)
    (draw : OrderedSample F (paperGridSize (n+1)))
    (fits : paperStencilAxes (n+1) ≤ n+1)
    (order : BlockLabel (Fin (paperStencilBlocks (n+1))) (Fin (paperStencilReserves (n+1)))
      (n+1) ≃ Fin (paperGridSize (n+1)))
    (good : tensorStencilGood W fits order draw)
    (projectionSize : (solutionProjection (sampleGrid draw) (recursiveSemaevAt n W draw.1)).card ≤
      (n+1)^4) :
    ¬ HasMaskedGridWitness (sampleGrid draw) (recursiveSemaevAt n W draw.1)
      (paperMaskCutoff (n+1) + 1) (paperMaskCount (n+1))
      (symmetricReadout (projectionPolynomial (sampleGrid draw) (recursiveSemaevAt n W draw.1))) := by
  let x := draw.2 ∘ order
  have distinct : Function.Injective x := draw.2.injective.comp order.injective
  let nodes := tensorStencilNodes (ell := paperStencilAxes (n+1)) x distinct
  let axes : Fin (paperStencilAxes (n+1)) ↪ Fin (n+1) :=
    ⟨Fin.castLE fits, fun _ _ h => Fin.ext (congrArg (fun i : Fin (n+1) => i.val) h)⟩
  let tested := Finset.univ.map axes
  have many : paperMaskCount (n+1) < tested.card := by
    rw [show tested.card = paperStencilAxes (n+1) by
      simp only [tested, Finset.card_map, Finset.card_univ, Fintype.card_fin]]
    exact Nat.lt_succ_self _
  have contained (j i) : nodes j i ⊆ sampleGrid draw :=
    tensorStencilNodes_subset x distinct _
      (fun label => Finset.mem_map.mpr ⟨order label, Finset.mem_univ _, rfl⟩) j i
  have wide (j i) (member : i ∈ tested) : paperMaskCutoff (n+1) + 1 ≤ (nodes j i).card - 1 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp member
    rw [tensorStencilNodes_card x distinct j (axes k) k.isLt, Nat.add_sub_cancel]
    exact (paperReadoutBudget large).1
  have roots (i : Fin (paperStencilBlocks (n+1)))
      (choice : Fin (paperStencilAxes (n+1)) → Option (Fin (paperStencilReserves (n+1)))) :
      eval (x ∘ (tensorBlockStencil _ _ _ _ fits).tuple i choice) (recursiveSemaevAt n W draw.1) ≠ 0 := by
    simpa only [tensorStencilSourceValue_eq_eval, Function.comp_def, x] using good.2 i choice
  have noRoot (i) (row : ∀ j, ↥(nodes i j)) :
      eval (fun j => (row j).val) (recursiveSemaevAt n W draw.1) ≠ 0 := by
    obtain ⟨choice, rfl⟩ := (tensorStencilPoint_bijective fits x distinct i).surjective row
    exact roots i choice
  have invertible : (gridReadoutMatrix nodes (recursiveSemaevAt n W draw.1)).det ≠ 0 :=
    (tensorSemaevReadout_evaluation_ne_zero_iff fits W x distinct draw.1 roots).mp good.1
  refine noMaskedGridWitness_of_readoutDet _ _ nodes tested contained many wide noRoot invertible
    (projectionPolynomial_monic _ _).ne_zero ?_
  rw [projectionPolynomial_natDegree]
  exact Nat.lt_succ_of_le projectionSize

/-- The specialization of Lemma 3 needed by the support invariant. -/
def PaperCoefficientTest (W : WeierstrassCurve.Affine F) (n : ℕ) : Prop :=
  ∀ (draw : OrderedSample F (paperGridSize (n+1))) (q : MvPolynomial (Fin (n+1)) F),
    (∀ i, q.degreeOf i < (sampleGrid draw).card) →
    IsMasked (paperMaskCutoff (n+1) + 1) (paperMaskCount (n+1)) q →
    (gridNormal (sampleGrid draw) (recursiveSemaevAt n W draw.1 * q)).totalDegree ≤
      paperLowerCap (n+1) - 1 → IsMasked (paperMaskCutoff (n+1)) (paperMaskCount (n+1)) q

open scoped Classical in
/-- With the coefficient test and elliptic-curve inputs, the paper's
lower bound fails with probability at most `(2+12*C)/r^3` on the original law. -/
theorem paperSemaevLowerBound_failure_le_of_coefficientTest
    [Algebra F K] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine F) [(W.baseChange K).IsElliptic]
    {m C : ℕ} (large : 96 ≤ m+2) (hC : C ≤ m+2)
    (density : paperGridSize (m+2) ^ (m+2) ≤ C * (m+2).factorial * Fintype.card F)
    (short₁ : (W.baseChange K).a₁ = 0) (short₂ : (W.baseChange K).a₂ = 0)
    (short₃ : (W.baseChange K).a₃ = 0) (two : (2 : K) ≠ 0) (arity : ((m+2 : ℕ) : K) ≠ 0)
    (fibre : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ 2*(m+2) →
      ∀ g : (W.baseChange K).Point, {x : (W.baseChange K).Point | k • x = g}.Finite)
    (odd : Odd (Nat.card W.Point))
    (hasse : |(Nat.card W.Point : ℝ) - ((Fintype.card F : ℝ) + 1)| ≤ 2 * Real.sqrt (Fintype.card F))
    (coefficientTest : PaperCoefficientTest W (m+1)) :
    uniformProbability (fun draw : UnorderedSample F (paperGridSize (m+2)) =>
      lastFallDegree (sharedGridSystem draw.2.val (recursiveSemaevAt (m+1) W draw.1)) <
        paperLowerCap (m+2)) ≤ (2 + 12 * (C : ℚ)) / ((m+2 : ℕ) : ℚ)^3 := by
  rw [← forgetGridOrderProbability]
  let fits := paperStencilAxes_le (m+2) (by omega)
  let order := paperStencilLabelOrdering (r := m+2) (by omega)
  have : (W.map (algebraMap F K)).IsElliptic := ‹(W.baseChange K).IsElliptic›
  have stencil := paperTensorStencilFailure_le (algebraMap F K) W short₁ short₂ short₃ two arity
    fibre large hC density fits order
  have estimate := paperSemaevLowerBound_failure_le_of_hasse (K := K) W (by omega) hC density
    (by simpa only [baseChangeSelfPointCard] using odd)
    (by simpa only [baseChangeSelfPointCard] using hasse)
    (tensorStencilGood W fits order) coefficientTest
    (fun draw good projectionSize => tensorStencilGood_excludes_projection
      (by omega) W draw fits order good projectionSize)
  calc
    _ ≤ uniformProbability (fun draw => ¬ tensorStencilGood W fits order draw) +
        12 * (C : ℚ) / ((m+2 : ℕ) : ℚ)^3 := estimate
    _ ≤ 2 / ((m+2 : ℕ) : ℚ)^3 + 12 * (C : ℚ) / ((m+2 : ℕ) : ℚ)^3 := add_le_add stencil le_rfl
    _ = _ := (add_div _ _ _).symm

/-- The uniform mean on the unordered grid and independent target. -/
def paperSemaevExpectedDegree (W : WeierstrassCurve.Affine F) (n : ℕ) : ℚ :=
  let Ω := UnorderedSample F (paperGridSize (n+1))
  (∑ draw : Ω, (lastFallDegree
    (sharedGridSystem draw.2.val (recursiveSemaevAt n W draw.1)) : ℚ)) / Fintype.card Ω

/-- Convert the failure estimate to the expected-degree bounds of Theorem 1. -/
theorem paperSemaevExpectedDegreeBounds (W : WeierstrassCurve.Affine F) (n : ℕ)
    (arity : 4 ≤ n+1) (gridFits : paperGridSize (n+1) ≤ Fintype.card F)
    {failure : ℚ} (failure_le_one : failure ≤ 1)
    (estimate : uniformProbability (fun draw : UnorderedSample F (paperGridSize (n+1)) =>
      lastFallDegree (sharedGridSystem draw.2.val (recursiveSemaevAt n W draw.1)) <
        paperLowerCap (n+1)) ≤ failure) :
    (1 - failure) * (((n+1-2 : ℕ) * paperGridSize (n+1) : ℕ) : ℚ) / 4 ≤
      paperSemaevExpectedDegree W n ∧
    paperSemaevExpectedDegree W n ≤ ((n+1) * (paperGridSize (n+1) - 1) + 1 : ℕ) := by
  classical
  let Ω := UnorderedSample F (paperGridSize (n+1))
  let degree (draw : Ω) := lastFallDegree (sharedGridSystem draw.2.val (recursiveSemaevAt n W draw.1))
  let cap := paperLowerCap (n+1)
  let upper := (n+1) * (paperGridSize (n+1) - 1) + 1
  have cardPositive : (0 : ℚ) < (Fintype.card Ω : ℚ) := by
    obtain ⟨B, _, hB⟩ := (Finset.univ : Finset F).exists_subset_card_eq
      (n := paperGridSize (n+1)) (by simpa only [Finset.card_univ] using gridFits)
    have : Nonempty Ω := ⟨(0, ⟨B, hB⟩)⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
  let bad := (Finset.univ : Finset Ω).filter (fun draw => degree draw < cap)
  let good := (Finset.univ : Finset Ω).filter (fun draw => ¬ degree draw < cap)
  have cards : bad.card + good.card = Fintype.card Ω := by
    simp only [bad, good, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hbad : (bad.card : ℚ) / (Fintype.card Ω : ℚ) ≤ failure := by
    simpa only [uniformProbability, Nat.card_eq_fintype_card, Fintype.card_subtype, bad] using estimate
  have goodFraction : 1 - failure ≤ (good.card : ℚ) / (Fintype.card Ω : ℚ) := by
    have h : ((bad.card : ℚ) + (good.card : ℚ)) = (Fintype.card Ω : ℚ) := by exact_mod_cast cards
    refine (sub_le_sub_left hbad 1).trans_eq ((sub_eq_iff_eq_add).2 ?_)
    rw [add_comm, ← add_div, h, div_self cardPositive.ne']
  constructor
  · have sumLower : (cap : ℚ) * (good.card : ℚ) ≤ ∑ draw : Ω, (degree draw : ℚ) := by
      calc
        _ = ∑ _draw ∈ good, (cap : ℚ) := by simp [mul_comm]
        _ ≤ ∑ draw ∈ good, (degree draw : ℚ) := Finset.sum_le_sum fun draw mem => by
          exact_mod_cast (Nat.le_of_not_gt (Finset.mem_filter.mp mem).2)
        _ ≤ ∑ draw : Ω, (degree draw : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good) (fun _ _ _ => by positivity)
    have scale : (((n+1-2 : ℕ) * paperGridSize (n+1) : ℕ) : ℚ) ≤ 4 * (cap : ℚ) := by
      exact_mod_cast (paperLowerCap_scale arity)
    change _ ≤ (∑ draw : Ω, (degree draw : ℚ)) / (Fintype.card Ω : ℚ)
    calc
      _ ≤ (1 - failure) * (cap : ℚ) := by
        apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 4)).2
        rw [mul_assoc, mul_comm (cap : ℚ) 4]
        exact mul_le_mul_of_nonneg_left scale (sub_nonneg.mpr failure_le_one)
      _ ≤ (cap : ℚ) * (good.card : ℚ) / (Fintype.card Ω : ℚ) := by
        rw [mul_comm (1 - failure), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left goodFraction (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_right sumLower cardPositive.le
  · have each (draw : Ω) : degree draw ≤ upper := by
      have count := orderedSample_gridTarget_count draw.2.val draw.2.property draw.1
      have nonempty : Nonempty {ordered : OrderedSample F (paperGridSize (n+1)) //
          ordered.1 = draw.1 ∧ sampleGrid ordered = draw.2.val} := by
        apply (Nat.card_pos_iff.mp ?_).1
        rw [count]
        exact Nat.factorial_pos _
      obtain ⟨⟨ordered, target, grid⟩⟩ := nonempty
      change lastFallDegree (sharedGridSystem draw.2.val (recursiveSemaevAt n W draw.1)) ≤ upper
      rw [← target, ← grid]
      exact paperSemaevUpperBound W n ordered
    change (∑ draw : Ω, (degree draw : ℚ)) / (Fintype.card Ω : ℚ) ≤ (upper : ℚ)
    apply (div_le_iff₀ cardPositive).2
    calc
      _ ≤ ∑ _draw : Ω, (upper : ℚ) := Finset.sum_le_sum fun draw _ => by exact_mod_cast each draw
      _ = _ := by simp [mul_comm]

end

end SemaevLastFall
