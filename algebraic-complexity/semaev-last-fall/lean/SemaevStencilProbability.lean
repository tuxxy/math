module

public import SemaevStencil
public import SemaevStencilBudget
public import SemaevLowerBound

/-!
# Stencil failure probability on the original sampling space

The symbolic determinant uses an independent target variable and one variable
per block or reserve label. Relabeling its variables identifies its zero event
with an event in the original ordered sample.
-/

@[expose] public section

namespace SemaevLastFall

open MvPolynomial

noncomputable section

universe u

/-- Arrange the block and reserve labels as coordinates of the ordered sample. -/
def stencilLabelOrdering {b s r N : ℕ} (size : b * r + s = N) :
    BlockLabel (Fin b) (Fin s) r ≃ Fin N :=
  (Fintype.equivFin _).trans (finCongr (by simpa using size))

theorem paperStencilAxes_le (r : ℕ) (positive : 0 < r) : paperStencilAxes r ≤ r := by
  unfold paperStencilAxes
  omega

/-- The canonical ordering when the paper's reserve and block sizes are used. -/
def paperStencilLabelOrdering {r : ℕ} (large : 32 ≤ r) :
    BlockLabel (Fin (paperStencilBlocks r)) (Fin (paperStencilReserves r)) r ≃
      Fin (paperGridSize r) := by
  apply stencilLabelOrdering
  have room := (paperReadoutBudget large).1
  unfold paperStencilReserves paperStencilBlocks
  rw [Nat.mul_comm (r^4+1) r]
  omega

/-- Supply the determinant variables using the independent target and the
injective ordered grid. -/
def orderedStencilValues {F L : Type*} {N : ℕ} (order : L ≃ Fin N)
    (draw : OrderedSample F N) : Option L → F :=
  fun z => z.elim draw.1 (draw.2 ∘ order)

variable {F K : Type u} [Field F] [Field K]

private theorem orderedStencilPolynomial_zero_probability [Fintype F] [DecidableEq F]
    {L : Type*} {N : ℕ}
    (order : L ≃ Fin N) (size : N ≤ Fintype.card F)
    (P : MvPolynomial (Option L) F) (nonzero : P ≠ 0) :
    uniformProbability (fun draw => eval (orderedStencilValues order draw) P = 0) ≤
      (P.totalDegree : ℚ) / (Fintype.card F - (N - 1) : ℕ) := by
  let coordinates : Option L ≃ Fin (N+1) := order.optionCongr.trans finSuccEquivLast.symm
  let Q := rename coordinates P
  have hQ : Q ≠ 0 := by
    intro zero
    apply nonzero
    apply rename_injective coordinates coordinates.injective
    simpa only [map_zero] using zero
  have values (draw : OrderedSample F N) :
      sampleValues draw ∘ coordinates = orderedStencilValues order draw := by
    funext z
    cases z <;> simp [coordinates, Equiv.optionCongr, orderedStencilValues, sampleValues,
      Function.comp_def]
  have event : (fun draw : OrderedSample F N => eval (sampleValues draw) Q = 0) =
      (fun draw => eval (orderedStencilValues order draw) P = 0) := by
    funext draw
    rw [show eval (sampleValues draw) Q = _ by
      rw [show Q = rename coordinates P by rfl, eval_rename, values]]
  have h := schwartzZippelWithoutReplacement_probability size Q hQ
  rw [event] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast totalDegree_rename_le coordinates P

/-- The polynomial determinant evaluated at the sampled labels and target. -/
def tensorStencilDetValue {b s r ell N : ℕ} (W : WeierstrassCurve F)
    (fits : ell ≤ r+1) (order : BlockLabel (Fin b) (Fin s) (r+1) ≃ Fin N)
    (draw : OrderedSample F N) : F :=
  eval (orderedStencilValues order draw)
    (symbolicSemaevReadout W (tensorBlockStencil b s (r+1) ell fits)
      (tensorClearingWeight fits)).det

/-- An actual Semaev source value at one tensor stencil tuple. -/
def tensorStencilSourceValue {b s r ell N : ℕ} (W : WeierstrassCurve F)
    (fits : ell ≤ r+1) (order : BlockLabel (Fin b) (Fin s) (r+1) ≃ Fin N)
    (draw : OrderedSample F N) (i : Fin b) (choice : Fin ell → Option (Fin s)) : F :=
  eval (orderedStencilValues order draw)
    (symbolicTestSource W ((tensorBlockStencil b s (r+1) ell fits).tuple i choice))

theorem tensorStencilSourceValue_eq_eval {b s r ell N : ℕ} (W : WeierstrassCurve F)
    (fits : ell ≤ r+1) (order : BlockLabel (Fin b) (Fin s) (r+1) ≃ Fin N)
    (draw : OrderedSample F N) (i : Fin b) (choice : Fin ell → Option (Fin s)) :
    tensorStencilSourceValue W fits order draw i choice =
      eval (fun k => draw.2 (order ((tensorBlockStencil b s (r+1) ell fits).tuple i choice k)))
        (recursiveSemaevAt r W draw.1) := by
  rw [tensorStencilSourceValue, recursiveSemaevAt_eval]
  change (symbolicTestSource W _).eval₂ (RingHom.id F) (orderedStencilValues order draw) = _
  unfold orderedStencilValues
  rw [symbolicTestSource_eval, WeierstrassCurve.map_id]
  rfl

/-- The clearing determinant and all stencil source values are nonzero. -/
def tensorStencilGood {b s r ell N : ℕ} (W : WeierstrassCurve F)
    (fits : ell ≤ r+1) (order : BlockLabel (Fin b) (Fin s) (r+1) ≃ Fin N)
    (draw : OrderedSample F N) : Prop :=
  tensorStencilDetValue W fits order draw ≠ 0 ∧
    ∀ i choice, tensorStencilSourceValue W fits order draw i choice ≠ 0

variable [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem tensorStencilSource_zero_probability [IsAlgClosed K] {b s r ell N : ℕ}
    (φ : F →+* K) (W : WeierstrassCurve F) [(W.map φ).IsElliptic]
    (fits : ell ≤ r+1) (order : BlockLabel (Fin b) (Fin s) (r+1) ≃ Fin N)
    (size : N ≤ Fintype.card F) :
    uniformProbability (fun draw => ∃ i choice, tensorStencilSourceValue W fits order draw i choice = 0) ≤
      ((2^r * b * (s+1)^ell : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  classical
  let Grid := Fin N ↪ F
  let Choice := Fin b × (Fin ell → Option (Fin s))
  let input (grid : Grid) (pair : Choice) (k : Fin (r+1)) :=
    grid (order ((tensorBlockStencil b s (r+1) ell fits).tuple pair.1 pair.2 k))
  let bad (draw : Grid × F) : Prop :=
    ∃ j : Choice, eval (input draw.1 j) (recursiveSemaevAt r W draw.2) = 0
  have hsource (draw : OrderedSample F N) :
      (∃ i choice, tensorStencilSourceValue W fits order draw i choice = 0) ↔
        bad (Equiv.prodComm F Grid draw) := by
    constructor
    · rintro ⟨i, choice, zero⟩
      rw [tensorStencilSourceValue_eq_eval] at zero
      exact ⟨(i, choice), zero⟩
    · rintro ⟨⟨i, choice⟩, zero⟩
      exact ⟨i, choice, (tensorStencilSourceValue_eq_eval W fits order draw i choice).trans zero⟩
  have hcard := Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodComm F Grid) hsource)
  have hcount := recursiveSemaevTestTargetZeroCount φ W r input
  have hnum : Fintype.card Choice * 2^r = 2^r * b * (s+1)^ell := by
    simp [Choice]
    ring
  have gridPos : 0 < Fintype.card Grid := by
    have ⟨embedding⟩ : Nonempty Grid := Function.Embedding.nonempty_of_card_le (by simpa using size)
    exact Fintype.card_pos_iff.mpr ⟨embedding⟩
  unfold uniformProbability
  rw [hcard, Fintype.card_prod]
  calc
    _ ≤ ((Fintype.card Grid * (Fintype.card Choice * 2^r) : ℕ) : ℚ) /
        ((Fintype.card F * Fintype.card Grid : ℕ) : ℚ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hcount
    _ = _ := by
      simp only [hnum, Nat.cast_mul]
      rw [mul_comm (Fintype.card F : ℚ) (Fintype.card Grid : ℚ),
        mul_div_mul_left _ _ (by exact_mod_cast (Nat.ne_of_gt gridPos))]

open scoped Classical in
/-- The two exceptional events are controlled by their degree and root budgets. -/
theorem tensorStencilFailure_le [IsAlgClosed K] {b s m ell N : ℕ}
    (φ : F →+* K) (W : WeierstrassCurve.Affine F) [(W.map φ).IsElliptic]
    (short₁ : (W.map φ).a₁ = 0) (short₂ : (W.map φ).a₂ = 0)
    (short₃ : (W.map φ).a₃ = 0) (two : (2 : K) ≠ 0) (mPositive : 0 < m)
    (arity : ((m+2 : ℕ) : K) ≠ 0)
    (fibre : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ 2*(m+2) →
      ∀ g : (W.map φ).Point, {x : (W.map φ).Point | k • x = g}.Finite)
    (fits : ell ≤ m+2) (order : BlockLabel (Fin b) (Fin s) (m+2) ≃ Fin N)
    (size : N ≤ Fintype.card F) (D : ℕ)
    (degree : b * (((m+3)*2^(m+1))*(s+1)^ell + ell*(s+1)^2 + (b-1)) ≤ D) :
    uniformProbability (fun draw => ¬ tensorStencilGood W fits order draw) ≤
      (D : ℚ) / (Fintype.card F - (N - 1) : ℕ) +
      ((2^(m+1) * b * (s+1)^ell : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  classical
  have hdet := orderedStencilPolynomial_zero_probability order size _
    (tensorSemaevReadout_det_ne_zero fits φ W short₁ short₂ short₃ two mPositive arity fibre)
  have hdegree := (tensorSemaevReadout_degree_le (by omega : 0 < m+1) fits W).trans degree
  have hdet' : uniformProbability (fun draw => tensorStencilDetValue W fits order draw = 0) ≤
      (D : ℚ) / (Fintype.card F - (N - 1) : ℕ) :=
    hdet.trans (div_le_div_of_nonneg_right (by exact_mod_cast hdegree) (by positivity))
  have hsource := tensorStencilSource_zero_probability φ W fits order size
  refine (uniformProbability_mono ?_).trans
    ((uniformProbability_union_le _ _).trans (add_le_add hdet' hsource))
  intro draw failed
  by_contra noFailure
  push Not at noFailure
  exact failed noFailure

private theorem ratio_le_inverse_cube {a den r : ℕ} (denPos : 0 < den)
    (rPos : 0 < r) (small : r^3 * a ≤ den) :
    (a : ℚ) / (den : ℚ) ≤ 1 / (r : ℚ)^3 := by
  apply (div_le_div_iff₀ (by exact_mod_cast denPos) (by positivity)).2
  rw [one_mul, mul_comm]
  exact_mod_cast small

open scoped Classical in
/-- Under the paper's bounded-density law the stencil failure probability is
at most two inverse cubes of the arity. -/
theorem paperTensorStencilFailure_le [IsAlgClosed K] {m C : ℕ}
    (φ : F →+* K) (W : WeierstrassCurve.Affine F) [(W.map φ).IsElliptic]
    (short₁ : (W.map φ).a₁ = 0) (short₂ : (W.map φ).a₂ = 0)
    (short₃ : (W.map φ).a₃ = 0) (two : (2 : K) ≠ 0)
    (arity : ((m+2 : ℕ) : K) ≠ 0)
    (fibre : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ 2*(m+2) →
      ∀ g : (W.map φ).Point, {x : (W.map φ).Point | k • x = g}.Finite)
    (hr : 96 ≤ m+2) (hC : C ≤ m+2)
    (density : paperGridSize (m+2) ^ (m+2) ≤ C * (m+2).factorial * Fintype.card F)
    (fits : paperStencilAxes (m+2) ≤ m+2)
    (order : BlockLabel (Fin (paperStencilBlocks (m+2))) (Fin (paperStencilReserves (m+2)))
      (m+2) ≃ Fin (paperGridSize (m+2))) :
    uniformProbability (fun draw => ¬ tensorStencilGood W fits order draw) ≤
      2 / ((m+2 : ℕ) : ℚ)^3 := by
  let r := m+2
  let N := paperGridSize r
  let p := Fintype.card F
  obtain ⟨_, size, _, _⟩ := paperDensityGuards p r C (by omega) hC density
  have hN : 0 < N := by unfold N paperGridSize; positivity
  have hp : 0 < p := Fintype.card_pos
  have hden : 0 < p-(N-1) := by omega
  have counts := paperStencilBudget p r C hr hC density
  have detBudget : paperStencilBlocks r *
      (((m+3)*2^(m+1))*(paperStencilReserves r+1)^paperStencilAxes r +
        paperStencilAxes r*(paperStencilReserves r+1)^2 + (paperStencilBlocks r-1)) ≤
      paperStencilDelta r := by
    have hgrid : N + 2^(r-1) = (m+3)*2^(m+1) := by
      rw [show N = (m+2)*2^(m+1) by rfl, show r-1 = m+1 by rfl]
      ring
    have hn : paperStencilReserves r + 1 ≤ N := by
      change N - r * paperStencilBlocks r + 1 ≤ N
      have blockPos : 1 ≤ r * paperStencilBlocks r :=
        Nat.succ_le_of_lt (by unfold paperStencilBlocks; positivity)
      omega
    have hb : paperStencilBlocks r - 1 = r^4 := by simp [paperStencilBlocks]
    unfold paperStencilDelta
    rw [← hgrid, hb]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)) _) _)
  have rootBudget : 2^(m+1) * paperStencilBlocks r *
      (paperStencilReserves r+1)^paperStencilAxes r = paperStencilRootBudget r := rfl
  have combined := tensorStencilFailure_le φ W short₁ short₂ short₃ two (by omega) arity
    fibre fits order size _ detBudget
  change _ ≤ (paperStencilDelta r : ℚ) / (p-(N-1) : ℕ) + _ at combined
  rw [rootBudget] at combined
  have detRatio := ratio_le_inverse_cube hden (by omega : 0 < r)
    (show r^3 * paperStencilDelta r ≤ p-(N-1) by omega)
  have rootRatio := ratio_le_inverse_cube hp (by omega : 0 < r) counts.2
  exact combined.trans ((add_le_add detRatio rootRatio).trans_eq (by ring))

end

end SemaevLastFall
