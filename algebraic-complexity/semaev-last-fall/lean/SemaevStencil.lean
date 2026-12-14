module

public import SemaevSimultaneousBlocks
public import SemaevSpecializationLabels
public import SemaevSourceFaces
public import SemaevLastFall
public import SemaevGridReadout

/-!
# The cleared Semaev stencil

The polynomial determinant over the parameter ring of ordered labels
and target specializes to an invertible matrix of fixed-sum blocks.
-/

@[expose] public section

namespace SemaevLastFall

open MvPolynomial

noncomputable section

universe u

variable {F K : Type u} [Field F] [Field K]

/-- The target is the distinguished `none` parameter. -/
def symbolicTestSource {L : Type*} {r : ℕ} (W : WeierstrassCurve F)
    (tuple : Fin (r + 1) → L) : MvPolynomial (Option L) F :=
  rename (Fin.snoc (α := fun _ => Option L) (some ∘ tuple) none) (recursiveSemaevAffine r W)

def symbolicTestPowerSum {L : Type*} {r : ℕ} (tuple : Fin r → L) (k : ℕ) :
    MvPolynomial (Option L) F := ∑ i, X (some (tuple i)) ^ k

theorem symbolicTestSource_eval {L : Type*} {r : ℕ} (φ : F →+* K) (W : WeierstrassCurve F)
    (x : L → K) (t : K) (tuple : Fin (r + 1) → L) :
    (symbolicTestSource W tuple).eval₂ φ (fun z => Option.elim z t x) =
      eval (Fin.snoc (α := fun _ => K) (x ∘ tuple) t) (recursiveSemaevAffine r (W.map φ)) := by
  rw [symbolicTestSource, eval₂_rename, eval₂_eq_eval_map, recursiveSemaevAffine_map]
  rw [Fin.comp_snoc]
  rfl

theorem symbolicTestPowerSum_eval {L : Type*} {r : ℕ} (φ : F →+* K)
    (x : L → K) (t : K) (tuple : Fin r → L) (k : ℕ) :
    (symbolicTestPowerSum (F := F) tuple k).eval₂ φ (fun z => Option.elim z t x) = ∑ i, x (tuple i) ^ k := by
  change eval₂Hom φ _ (symbolicTestPowerSum tuple k) = _
  simp [symbolicTestPowerSum]

/-- The distinguished tuple consists of the labels of the row's own block. -/
structure BlockStencil (b s r : ℕ) (J : Type*) where
  tuple : Fin b → J → Fin r → BlockLabel (Fin b) (Fin s) r
  designated : Fin b → J
  allowed : ∀ i j k, tuple i j k = .inl (i,k) ∨ ∃ a, tuple i j k = .inr a
  designated_iff : ∀ i j, (tuple i j = fun k => .inl (i,k)) ↔ j = designated i

def symbolicSemaevReadout {b s r : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (W : WeierstrassCurve F) (stencil : BlockStencil b s (r+1) J)
    (weights : Fin b → J → MvPolynomial (Option (BlockLabel (Fin b) (Fin s) (r+1))) F) :
    Matrix (Fin b) (Fin b) (MvPolynomial (Option (BlockLabel (Fin b) (Fin s) (r+1))) F) :=
  clearedReadout (fun i j => symbolicTestSource W (stencil.tuple i j)) weights
    (fun i j k => symbolicTestPowerSum (stencil.tuple i j) k.val)

open scoped Classical in
/-- A simultaneous elliptic specialization certifies nonvanishing of the
cleared determinant when the designated node weights are nonzero. -/
theorem symbolicSemaevReadout_det_ne_zero [IsAlgClosed K] {b s m : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J] (φ : F →+* K) (W : WeierstrassCurve.Affine F)
    [(W.map φ).IsElliptic] (short₁ : (W.map φ).a₁ = 0) (short₂ : (W.map φ).a₂ = 0)
    (short₃ : (W.map φ).a₃ = 0) (two : (2 : K) ≠ 0) (mPositive : 0 < m)
    (arity : ((m+2 : ℕ) : K) ≠ 0)
    (fibre : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ 2*(m+2) →
      ∀ g : (W.map φ).Point, {x : (W.map φ).Point | k • x = g}.Finite)
    (stencil : BlockStencil b s (m+2) J)
    (weights : Fin b → J → MvPolynomial (Option (BlockLabel (Fin b) (Fin s) (m+2))) F)
    (weightNonzero : ∀ (x : BlockLabel (Fin b) (Fin s) (m+2) → K), Function.Injective x →
      ∀ t i, (weights i (stencil.designated i)).eval₂ φ (fun z => Option.elim z t x) ≠ 0) :
    (symbolicSemaevReadout W stencil weights).det ≠ 0 := by
  classical
  let E := W.map φ
  obtain ⟨T, free, reserve, _, independent, _, rank⟩ :=
    exists_simultaneousSemaevBlocks E short₁ short₂ short₃ two m b s arity fibre
  obtain ⟨x, distinct, lifts⟩ := specializationLabelAbscissas (r := m+1)
    (by omega) T free reserve independent
  obtain ⟨t, tLift⟩ := specializationTargetAbscissa T free reserve independent
  have shape (i : Fin b) (j : J) :
      (symbolicTestSource W (stencil.tuple i j)).eval₂ φ (fun z => Option.elim z t x) = 0 ↔
      j = stencil.designated i := by
    rw [symbolicTestSource_eval, recursiveSemaevZeroIffDesignatedTuple E T free reserve independent t x
      tLift lifts i _ (stencil.allowed i j), stencil.designated_iff]
  let evaluate := eval₂Hom φ (fun z => Option.elim z t x)
  apply clearedReadoutNonzeroOfSpecialization evaluate _ _ _ stencil.designated
  · exact fun i => (shape i _).mpr rfl
  · exact fun i j h => fun zero => h ((shape i j).mp zero)
  · exact weightNonzero x distinct t
  · have designated (i : Fin b) : stencil.tuple i (stencil.designated i) = fun j => .inl (i,j) :=
      (stencil.designated_iff i _).mpr rfl
    have xCoord (l : BlockLabel (Fin b) (Fin s) (m+2)) : (pointOfLabel T free reserve l).xRep 0 = x l := by
      have p := congrArg semaevProjectivePair (lifts l)
      rw [semaevProjectivePair_abscissa] at p
      exact congrArg Prod.fst p
    change (Matrix.of (fun i k : Fin b => (symbolicTestPowerSum (F := F)
      (stencil.tuple i (stencil.designated i)) k.val).eval₂ φ (fun z => Option.elim z t x))).det ≠ 0
    simp_rw [symbolicTestPowerSum_eval, designated, ← xCoord]
    exact rank

/-! ## The tensor stencil of Section 6 -/

/-- At an active axis the nodes are its own block label and all reserves. -/
def stencilNode {b s r : ℕ} (i : Fin b) (k : Fin r) : Option (Fin s) → BlockLabel (Fin b) (Fin s) r :=
  fun j => j.elim (.inl (i,k)) Sum.inr

theorem stencilNode_injective {b s r : ℕ} (i : Fin b) (k : Fin r) :
    Function.Injective (stencilNode (s := s) i k) := by
  intro a c h
  cases a <;> cases c <;> simp_all [stencilNode]

/-- Choices on the first `ell` axes. The other axes are fixed to their
designated nodes, as in the paper. -/
def tensorBlockStencil (b s r ell : ℕ) (fits : ell ≤ r) :
    BlockStencil b s r (Fin ell → Option (Fin s)) where
  tuple i j k := if h : k.val < ell then stencilNode i k (j ⟨k.val,h⟩) else .inl (i,k)
  designated _ := fun _ => none
  allowed i j k := by
    split
    · rename_i h
      cases h' : j ⟨k.val,h⟩ with
      | none => exact Or.inl rfl
      | some a => exact Or.inr ⟨a,rfl⟩
    · exact Or.inl rfl
  designated_iff i j := by
    constructor
    · intro eq
      funext k
      have atAxis := congrFun eq (k.castLE fits)
      simp only [Fin.val_castLE, k.isLt, dite_eq_left] at atAxis
      cases h : j k with
      | none => rfl
      | some x => simp [h, stencilNode] at atAxis
    · intro eq
      subst j
      funext k
      split <;> rfl

/-- Multiply by the ordered product of differences, omitting the
denominator of the selected node on each active axis. The ordered product
is the square of a Vandermonde up to sign and has degree below `N²`. -/
def tensorClearingWeight {b s r ell : ℕ} (fits : ell ≤ r) (i : Fin b)
    (choice : Fin ell → Option (Fin s)) : MvPolynomial (Option (BlockLabel (Fin b) (Fin s) r)) F :=
  ∏ k : Fin ell, ∏ a ∈ Finset.univ.erase (choice k),
    lagrangeDenominator (fun x => X (some (stencilNode i (k.castLE fits) x))) a

theorem tensorClearingWeight_eval {b s r ell : ℕ} (fits : ell ≤ r) (φ : F →+* K)
    (x : BlockLabel (Fin b) (Fin s) r → K) (t : K) (i : Fin b)
    (choice : Fin ell → Option (Fin s)) :
    (tensorClearingWeight fits i choice).eval₂ φ (fun z => Option.elim z t x) =
      ∏ k : Fin ell, ∏ a ∈ Finset.univ.erase (choice k),
        lagrangeDenominator (fun node => x (stencilNode i (k.castLE fits) node)) a := by
  change eval₂Hom φ _ (tensorClearingWeight fits i choice) = _
  simp [tensorClearingWeight, lagrangeDenominator]

theorem tensorClearingWeight_nonzero {b s r ell : ℕ} (fits : ell ≤ r) (φ : F →+* K)
    (x : BlockLabel (Fin b) (Fin s) r → K) (distinct : Function.Injective x) (t : K) (i : Fin b)
    (choice : Fin ell → Option (Fin s)) :
    (tensorClearingWeight fits i choice).eval₂ φ (fun z => Option.elim z t x) ≠ 0 := by
  rw [tensorClearingWeight_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  apply Finset.prod_ne_zero_iff.mpr
  intro a _
  exact lagrangeDenominatorNonzero (distinct.comp (stencilNode_injective i (k.castLE fits))) a

open scoped Classical in
/-- Nonzero polynomial determinant for the reserve-and-designated stencil. -/
theorem tensorSemaevReadout_det_ne_zero [IsAlgClosed K] {b s m ell : ℕ}
    (fits : ell ≤ m + 2) (φ : F →+* K) (W : WeierstrassCurve.Affine F)
    [(W.map φ).IsElliptic] (short₁ : (W.map φ).a₁ = 0) (short₂ : (W.map φ).a₂ = 0)
    (short₃ : (W.map φ).a₃ = 0) (two : (2 : K) ≠ 0) (mPositive : 0 < m)
    (arity : ((m+2 : ℕ) : K) ≠ 0)
    (fibre : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ 2*(m+2) →
      ∀ g : (W.map φ).Point, {x : (W.map φ).Point | k • x = g}.Finite) :
    (symbolicSemaevReadout W (tensorBlockStencil b s (m+2) ell fits)
      (tensorClearingWeight fits)).det ≠ 0 := by
  apply symbolicSemaevReadout_det_ne_zero φ W short₁ short₂ short₃ two mPositive arity fibre
  intro x distinct t i
  exact tensorClearingWeight_nonzero fits φ x distinct t i _

theorem symbolicTestSource_degree_le {L : Type*} {r : ℕ} (positive : 0 < r)
    (W : WeierstrassCurve F) (tuple : Fin (r+1) → L) :
    (symbolicTestSource W tuple).totalDegree ≤ (r+2)*2^r := by
  classical
  apply (totalDegree_rename_le _ _).trans
  unfold totalDegree
  apply Finset.sup_le_iff.mpr
  intro exponent inSupport
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc
    _ ≤ ∑ _i : Fin (r+2), (2:ℕ)^r := Finset.sum_le_sum fun i _ =>
      (MvPolynomial.degreeOf_le_iff.mp (recursiveSemaevAffine_degreeOf_le r positive W i))
        exponent inSupport
    _ = _ := by simp

theorem symbolicTestPowerSum_degree_le {L : Type*} {r : ℕ} (tuple : Fin r → L) (k : ℕ) :
    (symbolicTestPowerSum (F := F) tuple k).totalDegree ≤ k := by
  unfold symbolicTestPowerSum
  apply totalDegree_finsetSum_le
  intro i _
  simp [totalDegree_X_pow]

theorem tensorClearingWeight_degree_le {b s r ell : ℕ} (fits : ell ≤ r)
    (i : Fin b) (choice : Fin ell → Option (Fin s)) :
    (tensorClearingWeight (F := F) fits i choice).totalDegree ≤ ell * (s+1)^2 := by
  have denom (k : Fin ell) (a : Option (Fin s)) :
      (lagrangeDenominator (F := MvPolynomial (Option (BlockLabel (Fin b) (Fin s) r)) F)
        (fun x => X (some (stencilNode i (k.castLE fits) x))) a).totalDegree ≤ s+1 := by
    unfold lagrangeDenominator
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase a, (1:ℕ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [sub_eq_add_neg]
        exact (totalDegree_add _ _).trans (by simp)
      _ ≤ _ := by simp
  have axis (k : Fin ell) : (∏ a ∈ Finset.univ.erase (choice k),
      lagrangeDenominator (F := MvPolynomial (Option (BlockLabel (Fin b) (Fin s) r)) F)
        (fun x => X (some (stencilNode i (k.castLE fits) x))) a).totalDegree ≤ (s+1)^2 := by
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _a ∈ Finset.univ.erase (choice k), (s+1) := Finset.sum_le_sum fun a _ => denom k a
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_two]
        apply Nat.mul_le_mul_right
        simp
  unfold tensorClearingWeight
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun k _ => axis k).trans_eq (by simp))

/-- The determinant degree budget in Section 6. The clearing weights use
the ordered differences, so a square rather than a single Vandermonde is
allowed in the estimate. -/
theorem tensorSemaevReadout_degree_le {b s r ell : ℕ} (positive : 0 < r)
    (fits : ell ≤ r + 1) (W : WeierstrassCurve F) :
    (symbolicSemaevReadout W (tensorBlockStencil b s (r+1) ell fits)
      (tensorClearingWeight fits)).det.totalDegree ≤
      b * (((r+2)*2^r)*(s+1)^ell + ell*(s+1)^2 + (b-1)) := by
  have h := detDegreeBound (symbolicSemaevReadout W (tensorBlockStencil b s (r+1) ell fits)
    (tensorClearingWeight fits)) (((r+2)*2^r)*(s+1)^ell + ell*(s+1)^2 + (b-1))
  rw [Fintype.card_fin] at h
  apply h
  intro i k
  unfold symbolicSemaevReadout clearedReadout
  apply totalDegree_finsetSum_le
  intro choice _
  have sources : (∏ j ∈ Finset.univ.erase choice,
      symbolicTestSource W ((tensorBlockStencil b s (r+1) ell fits).tuple i j)).totalDegree ≤
      ((r+2)*2^r)*(s+1)^ell := by
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase choice, (r+2)*2^r := Finset.sum_le_sum fun _ _ =>
        symbolicTestSource_degree_le positive W _
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
        apply Nat.mul_le_mul_left
        simp
  have bound := Nat.add_le_add (Nat.add_le_add (tensorClearingWeight_degree_le (F := F) fits i choice)
    sources) ((symbolicTestPowerSum_degree_le (F := F)
      ((tensorBlockStencil b s (r+1) ell fits).tuple i choice) k.val).trans (Nat.le_pred_of_lt k.isLt))
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (totalDegree_mul _ _) _).trans
    (by simpa only [Nat.add_comm (ell*(s+1)^2), Nat.pred_eq_sub_one] using bound))

section EvalStencil

variable [DecidableEq F]

def stencilNodeEmbedding {b s r : ℕ} (x : BlockLabel (Fin b) (Fin s) r → F)
    (distinct : Function.Injective x) (i : Fin b) (k : Fin r) : Option (Fin s) ↪ F :=
  ⟨x ∘ stencilNode i k, distinct.comp (stencilNode_injective i k)⟩

/-- The actual node sets of the tensor readout on a labelled grid. -/
def tensorStencilNodes {b s r ell : ℕ} (x : BlockLabel (Fin b) (Fin s) r → F)
    (distinct : Function.Injective x) (i : Fin b) (k : Fin r) : Finset F :=
  if k.val < ell then Finset.univ.map (stencilNodeEmbedding x distinct i k)
  else {x (.inl (i,k))}

omit [Field F] [DecidableEq F] in
theorem tensorStencilNodes_card {b s r ell : ℕ} (x : BlockLabel (Fin b) (Fin s) r → F)
    (distinct : Function.Injective x) (i : Fin b) (k : Fin r) (active : k.val < ell) :
    (tensorStencilNodes (ell := ell) x distinct i k).card = s+1 := by
  simp [tensorStencilNodes, active]

omit [Field F] [DecidableEq F] in
theorem tensorStencilNodes_subset {b s r ell : ℕ} (x : BlockLabel (Fin b) (Fin s) r → F)
    (distinct : Function.Injective x) (grid : Finset F) (contained : ∀ label, x label ∈ grid)
    (i : Fin b) (k : Fin r) : tensorStencilNodes (ell := ell) x distinct i k ⊆ grid := by
  intro node member
  unfold tensorStencilNodes at member
  split at member
  · obtain ⟨label, _, rfl⟩ := Finset.mem_map.mp member
    exact contained (stencilNode i k label)
  · rw [Finset.mem_singleton.mp member]
    exact contained _

def tensorStencilPoint {b s r ell : ℕ} (fits : ell ≤ r)
    (x : BlockLabel (Fin b) (Fin s) r → F) (distinct : Function.Injective x) (i : Fin b)
    (choice : Fin ell → Option (Fin s)) (k : Fin r) :
    ↥(tensorStencilNodes (ell := ell) x distinct i k) :=
  ⟨x ((tensorBlockStencil b s r ell fits).tuple i choice k), by
    by_cases active : k.val < ell
    · simp only [tensorStencilNodes, active, ite_eq_left, tensorBlockStencil, dite_eq_left]
      exact Finset.mem_map.mpr ⟨choice ⟨k.val,active⟩, Finset.mem_univ _, rfl⟩
    · simp [tensorStencilNodes, active, tensorBlockStencil]⟩

omit [Field F] [DecidableEq F] in
theorem tensorStencilPoint_bijective {b s r ell : ℕ} (fits : ell ≤ r)
    (x : BlockLabel (Fin b) (Fin s) r → F) (distinct : Function.Injective x) (i : Fin b) :
    Function.Bijective (tensorStencilPoint fits x distinct i) := by
  constructor
  · intro j j' h
    funext k
    have eq := congrArg (fun row : ∀ l, ↥(tensorStencilNodes (ell := ell) x distinct i l) =>
      (row (k.castLE fits)).val) h
    change x ((tensorBlockStencil b s r ell fits).tuple i j (k.castLE fits)) =
      x ((tensorBlockStencil b s r ell fits).tuple i j' (k.castLE fits)) at eq
    apply stencilNode_injective i (k.castLE fits)
    apply distinct
    simpa [tensorBlockStencil, k.isLt] using eq
  · intro row
    have available (k : Fin ell) : ∃ a : Option (Fin s), x (stencilNode i (k.castLE fits) a) =
        (row (k.castLE fits)).val := by
      have mem := (row (k.castLE fits)).property
      simp only [tensorStencilNodes, Fin.val_castLE, k.isLt, ite_eq_left] at mem
      obtain ⟨a, _, eq⟩ := Finset.mem_map.mp mem
      exact ⟨a, eq⟩
    choose choice h using available
    refine ⟨choice, ?_⟩
    funext k
    apply Subtype.ext
    change x ((tensorBlockStencil b s r ell fits).tuple i choice k) = (row k).val
    by_cases active : k.val < ell
    · have hh := h ⟨k.val,active⟩
      have eq : (Fin.mk k.val active : Fin ell).castLE fits = k := rfl
      rw [eq] at hh
      simpa [tensorBlockStencil, active] using hh
    · have mem : (row k).val ∈ ({x (.inl (i,k))} : Finset F) := by
        simpa [tensorStencilNodes, active] using (row k).property
      simpa [tensorBlockStencil, active] using (Finset.mem_singleton.mp mem).symm

private theorem topLagrangeWeight_map {D : Type*} [Fintype D] [DecidableEq D] (e : D ↪ F) (j : D) :
    topLagrangeWeight (Finset.univ.map e) (e j) = (lagrangeDenominator e j)⁻¹ := by
  have on : e j ∈ Finset.univ.map e := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have injective : Set.InjOn (id : F → F) (Finset.univ.map e) := fun _ _ _ _ h => h
  rw [topLagrangeWeight, ← Lagrange.natDegree_basis injective on]
  change (Lagrange.basis _ id (e j)).leadingCoeff = _
  rw [Lagrange.leadingCoeff_basis injective on]
  simp only [id_eq, ← Finset.map_erase, Finset.prod_map, lagrangeDenominator]

private theorem tensorStencilPoint_weights {b s r ell : ℕ} (fits : ell ≤ r)
    (x : BlockLabel (Fin b) (Fin s) r → F) (distinct : Function.Injective x) (i : Fin b)
    (choice : Fin ell → Option (Fin s)) :
    (∏ k : Fin r, topLagrangeWeight (tensorStencilNodes (ell := ell) x distinct i k)
      (tensorStencilPoint fits x distinct i choice k)) =
    ∏ k : Fin ell, (lagrangeDenominator (fun a => x (stencilNode i (k.castLE fits) a)) (choice k))⁻¹ := by
  let e : Fin ell ↪ Fin r := ⟨Fin.castLE fits, fun _ _ h =>
    Fin.ext (congrArg (fun j : Fin r => j.val) h)⟩
  let weight (k : Fin r) := topLagrangeWeight (tensorStencilNodes (ell := ell) x distinct i k)
    (tensorStencilPoint fits x distinct i choice k)
  have inactive (k : Fin r) (notTested : k ∉ Finset.univ.map e) : weight k = 1 := by
    have notActive : ¬ k.val < ell := by
      intro active
      exact notTested (Finset.mem_map.mpr ⟨⟨k.val,active⟩, Finset.mem_univ _, rfl⟩)
    simp [weight, tensorStencilNodes, notActive, tensorStencilPoint, tensorBlockStencil,
      topLagrangeWeight, Lagrange.basis_singleton]
  change (∏ k, weight k) = _
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)) (fun k _ h => inactive k h),
    Finset.prod_map]
  refine Finset.prod_congr rfl fun k _ => ?_
  change weight (k.castLE fits) = _
  have active := k.isLt
  simp only [weight, tensorStencilNodes, Fin.val_castLE, active, ite_eq_left,
    tensorStencilPoint, tensorBlockStencil, dite_eq_left]
  exact topLagrangeWeight_map (stencilNodeEmbedding x distinct i (k.castLE fits)) (choice k)

/-- On the nonvanishing event the cleared determinant is invertible
exactly when the actual tensor readout matrix is invertible. -/
theorem tensorSemaevReadout_evaluation_ne_zero_iff {b s r ell : ℕ} (fits : ell ≤ r+1)
    (W : WeierstrassCurve F) (x : BlockLabel (Fin b) (Fin s) (r+1) → F)
    (distinct : Function.Injective x) (t : F)
    (noRoot : ∀ i (choice : Fin ell → Option (Fin s)),
      eval (x ∘ (tensorBlockStencil b s (r+1) ell fits).tuple i choice) (recursiveSemaevAt r W t) ≠ 0) :
    eval (fun z => Option.elim z t x)
        (symbolicSemaevReadout W (tensorBlockStencil b s (r+1) ell fits)
          (tensorClearingWeight fits)).det ≠ 0 ↔
      (gridReadoutMatrix (tensorStencilNodes (ell := ell) x distinct) (recursiveSemaevAt r W t)).det ≠ 0 := by
  classical
  let J := Fin ell → Option (Fin s)
  let tuple := (tensorBlockStencil b s (r+1) ell fits).tuple
  let v (i : Fin b) (k : Fin ell) (a : Option (Fin s)) := x (stencilNode i (k.castLE fits) a)
  let source (i : Fin b) (j : J) := eval (x ∘ tuple i j) (recursiveSemaevAt r W t)
  let rows (i : Fin b) (j : J) (k : Fin b) := ∑ l, x (tuple i j l) ^ k.val
  let weights (i : Fin b) (ch : J) := ∏ k, (lagrangeDenominator (v i k) (ch k))⁻¹
  let scale (i : Fin b) := ∏ k, ∏ a, lagrangeDenominator (v i k) a
  have vBound (i : Fin b) (k : Fin ell) (a : Option (Fin s)) : lagrangeDenominator (v i k) a ≠ 0 :=
    lagrangeDenominatorNonzero (distinct.comp (stencilNode_injective i (k.castLE fits))) a
  have scaleNe (i : Fin b) : scale i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => Finset.prod_ne_zero_iff.mpr (fun a _ => vBound i k a))
  let spec := eval₂Hom (RingHom.id F) (fun z => Option.elim z t x)
  have sourceEval (i : Fin b) (j : J) : spec (symbolicTestSource W (tuple i j)) = source i j := by
    rw [show spec (symbolicTestSource W (tuple i j)) =
      (symbolicTestSource W (tuple i j)).eval₂ (RingHom.id F) (fun z => Option.elim z t x) from rfl,
      symbolicTestSource_eval, WeierstrassCurve.map_id]
    exact (recursiveSemaevAt_eval r W t (x ∘ tuple i j)).symm
  have weightEval (i : Fin b) (ch : J) : spec (tensorClearingWeight fits i ch) = scale i * weights i ch := by
    rw [show spec (tensorClearingWeight fits i ch) = (tensorClearingWeight fits i ch).eval₂
      (RingHom.id F) (fun z => Option.elim z t x) from rfl, tensorClearingWeight_eval]
    change _ = (∏ k, ∏ a, lagrangeDenominator (v i k) a) * ∏ k, (lagrangeDenominator (v i k) (ch k))⁻¹
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (ch k)), mul_assoc,
      mul_inv_cancel₀ (vBound i k (ch k)), mul_one]
  have rowsEval (i : Fin b) (j : J) (k : Fin b) : spec (symbolicTestPowerSum (tuple i j) k.val) = rows i j k :=
    symbolicTestPowerSum_eval (RingHom.id F) x t (tuple i j) k.val
  have specShape : spec.mapMatrix (symbolicSemaevReadout W (tensorBlockStencil b s (r+1) ell fits)
      (tensorClearingWeight fits)) = clearedReadout source (fun i j => scale i * weights i j) rows := by
    unfold symbolicSemaevReadout
    rw [clearedReadoutMap]
    change clearedReadout (fun i j => spec (symbolicTestSource W (tuple i j)))
      (fun i j => spec (tensorClearingWeight fits i j))
      (fun i j k => spec (symbolicTestPowerSum (tuple i j) k.val)) = _
    simp only [sourceEval, weightEval, rowsEval]
    rfl
  have actualShape : Matrix.of (fun i k => ∑ j : J, weights i j * (rows i j k / source i j)) =
      gridReadoutMatrix (tensorStencilNodes (ell := ell) x distinct) (recursiveSemaevAt r W t) := by
    ext i k
    let e := Equiv.ofBijective (tensorStencilPoint fits x distinct i)
      (tensorStencilPoint_bijective fits x distinct i)
    unfold gridReadoutMatrix tensorGridReadout
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro choice _
    change weights i choice * (rows i choice k / source i choice) =
      (∏ j, topLagrangeWeight (tensorStencilNodes (ell := ell) x distinct i j)
        (tensorStencilPoint fits x distinct i choice j)) * (rows i choice k / source i choice)
    rw [tensorStencilPoint_weights fits x distinct i choice]
  change spec (symbolicSemaevReadout W (tensorBlockStencil b s (r+1) ell fits)
    (tensorClearingWeight fits)).det ≠ 0 ↔ _
  rw [spec.map_det, specShape, clearedReadout_det_ne_zero_iff source weights rows scale noRoot scaleNe,
    actualShape]

end EvalStencil

end

end SemaevLastFall
