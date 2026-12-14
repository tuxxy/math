module

public import SemaevRecursiveSource
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring

/-!
# Axis coefficients of the recursive Semaev source

An affine axis slice is the same polynomial law with one pair replaced
by the indeterminate and 1.
-/

@[expose] public section

namespace SemaevLastFall

open Polynomial WeierstrassCurve

universe u
variable {A : Type u} [CommRing A]

/-- Specialize every input other than the specified affine axis. -/
noncomputable def recursiveSemaevAxis (n : ℕ) (W : WeierstrassCurve A)
    (z : Fin (n+2) → A×A) (axis : Fin (n+2)) : A[X] :=
  recursiveSemaev n (W.map C) (Function.update (fun i => mapSemaevPair C (z i)) axis (X,1))

private theorem castAddNeNatAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have same := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at same
  omega

private theorem updateAppendLeft {T : Type*} {m n : ℕ} (xs : Fin m → T) (ys : Fin n → T)
    (i : Fin m) (x : T) :
    Function.update (Fin.append xs ys) (Fin.castAdd n i) x =
      Fin.append (Function.update xs i x) ys := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    by_cases same : j = i
    · subst j
      simp
    · rw [Function.update_of_ne (fun h => same (Fin.castAdd_injective m n h))]
      simp [same]
  | right j =>
    rw [Function.update_of_ne (castAddNeNatAdd _ _).symm]
    simp

private theorem updateAppendRight {T : Type*} {m n : ℕ} (xs : Fin m → T) (ys : Fin n → T)
    (i : Fin n) (x : T) :
    Function.update (Fin.append xs ys) (Fin.natAdd m i) x =
      Fin.append xs (Function.update ys i x) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    rw [Function.update_of_ne (castAddNeNatAdd _ _)]
    simp
  | right j =>
    by_cases same : j = i
    · subst j
      simp
    · have different : Fin.natAdd m j ≠ Fin.natAdd m i := by
        intro eq
        apply same
        apply Fin.ext
        have h := congrArg Fin.val eq
        simpa using h
      rw [Function.update_of_ne different]
      simp [same]

private theorem mapAppend {T U : Type*} {m n : ℕ} (f : T → U) (xs : Fin m → T) (ys : Fin n → T) :
    (fun j => f (Fin.append xs ys j)) =
      Fin.append (fun i => f (xs i)) (fun j => f (ys j)) := by
  funext j
  induction j using Fin.addCases <;> simp

theorem recursiveSemaev_append (n : ℕ) (W : WeierstrassCurve A)
    (xs : Fin (n+2) → A×A) (ys : Fin 2 → A×A) :
    recursiveSemaev (n+2) W (Fin.append xs ys) =
      (recursiveSemaevSlice (n+1) W xs).resultant
        (ternarySemaevPolynomial W (ys 0) (ys 1)) (2^(n+1)) 2 := by
  rw [recursiveSemaev_step]
  have head : (fun i : Fin (n+2) => Fin.append xs ys (Fin.castAdd 2 i)) = xs :=
    funext fun i => Fin.append_left xs ys i
  rw [head, Fin.append_right xs ys (0 : Fin 2), Fin.append_right xs ys (1 : Fin 2)]

private theorem bivariateAxisSwap (n : ℕ) (W : WeierstrassCurve A)
    (z : Fin (n+1) → A×A) (axis : Fin (n+1)) :
    Polynomial.Bivariate.swap
      (recursiveSemaevSlice n (W.map C)
        (Function.update (fun i => mapSemaevPair C (z i)) axis (X,1))) =
      recursiveSemaevAxis n (W.map C)
        (Fin.snoc (fun i => mapSemaevPair C (z i)) (X,1)) axis.castSucc := by
  unfold recursiveSemaevAxis recursiveSemaevSlice
  rw [show (Polynomial.Bivariate.swap (R := A))
      (recursiveSemaev n _ _) =
      (Polynomial.Bivariate.swap (R := A)).toRingHom (recursiveSemaev n _ _) from rfl,
    recursiveSemaev_map]
  congr 1
  · ext <;> simp [Polynomial.Bivariate.swap_C_C]
  · funext j
    induction j using Fin.lastCases with
    | last =>
      rw [Function.update_of_ne ((Fin.castSucc_ne_last axis).symm)]
      simp [mapSemaevPair, Polynomial.Bivariate.swap_Y]
    | cast j =>
      by_cases equal : j = axis
      · subst j
        simp [mapSemaevPair, Polynomial.Bivariate.swap_X]
      · have different : j.castSucc ≠ axis.castSucc :=
          fun h => equal (Fin.castSucc_injective _ h)
        simp [mapSemaevPair, equal, different, Polynomial.Bivariate.swap_C_C]

private theorem sliceInfinityUpdate (n : ℕ) (W : WeierstrassCurve A)
    (z : Fin (n+1) → A×A) (axis : Fin (n+1)) :
    recursiveSemaev n (W.map C)
      (Function.update (Fin.snoc (fun i => mapSemaevPair C (z i)) (X,1)) axis.castSucc (1,0)) =
      recursiveSemaevSlice n W (Function.update z axis (1,0)) := by
  unfold recursiveSemaevSlice
  congr 1
  funext j
  induction j using Fin.lastCases with
  | last =>
    simp [Function.update_of_ne (Fin.castSucc_ne_last axis).symm]
  | cast j =>
    by_cases equal : j = axis
    · subst j
      simp [mapSemaevPair]
    · have different : j.castSucc ≠ axis.castSucc :=
        fun h => equal (Fin.castSucc_injective _ h)
      simp [equal, different]

private theorem bivariateCoefficientLedger (f : A[X][X]) (m : ℕ) (top : A[X])
    (bound : (Polynomial.Bivariate.swap f).natDegree ≤ m)
    (atTop : (Polynomial.Bivariate.swap f).coeff m = top) :
    (∀ i, (f.coeff i).natDegree ≤ m) ∧
      (∀ i, top.coeff i = (f.coeff i).coeff m) := by
  constructor
  · intro i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j high
    rw [← bivariateCoeffSwap f j i, coeff_eq_zero_of_natDegree_lt (bound.trans_lt high), coeff_zero]
  · intro i
    rw [← atTop, bivariateCoeffSwap]

private theorem ternaryPolynomialComm (W : WeierstrassCurve A) (p q : A×A) :
    ternarySemaevPolynomial W p q = ternarySemaevPolynomial W q p := by
  have lead : ternaryLeading p q = ternaryLeading q p := by simp only [ternaryLeading]; ring
  have lin : ternaryLinear W p q = ternaryLinear W q p := by simp only [ternaryLinear]; ring
  have cst : ternaryConstant W p q = ternaryConstant W q p := by simp only [ternaryConstant]; ring
  simp only [ternarySemaevPolynomial, lead, lin, cst]

private theorem ternaryValueSwapFirstLast (W : WeierstrassCurve A) (p q r : A×A) :
    ternarySemaevValue W p q r = ternarySemaevValue W r q p := by
  simp only [ternarySemaevValue, ternaryLeading, ternaryLinear, ternaryConstant]
  ring

private theorem ternaryRightAxisLedger (W : WeierstrassCurve A) (ys : Fin 2 → A×A) (axis : Fin 2) :
    let yVar := Function.update (fun i => mapSemaevPair C (ys i)) axis (X,1)
    let yTop := Function.update ys axis (1,0)
    let g := ternarySemaevPolynomial (W.map C) (yVar 0) (yVar 1)
    let gTop := ternarySemaevPolynomial W (yTop 0) (yTop 1)
    (∀ i, (g.coeff i).natDegree ≤ 2) ∧ (∀ i, gTop.coeff i = (g.coeff i).coeff 2) := by
  dsimp only
  fin_cases axis
  · change (∀ i, ((ternarySemaevPolynomial (W.map C) (X,1)
        (mapSemaevPair C (ys 1))).coeff i).natDegree ≤ 2) ∧
      (∀ i, (ternarySemaevPolynomial W (1,0) (ys 1)).coeff i =
        ((ternarySemaevPolynomial (W.map C) (X,1) (mapSemaevPair C (ys 1))).coeff i).coeff 2)
    rw [ternaryPolynomialComm _ (X,1), ternaryPolynomialComm _ (1,0)]
    exact ⟨(ternaryBivariateCoefficientLedger W (ys 1)).1,
      fun i => ((ternaryBivariateCoefficientLedger W (ys 1)).2 i).symm⟩
  · change (∀ i, ((ternarySemaevPolynomial (W.map C) (mapSemaevPair C (ys 0))
        (X,1)).coeff i).natDegree ≤ 2) ∧
      (∀ i, (ternarySemaevPolynomial W (ys 0) (1,0)).coeff i =
        ((ternarySemaevPolynomial (W.map C) (mapSemaevPair C (ys 0)) (X,1)).coeff i).coeff 2)
    exact ⟨(ternaryBivariateCoefficientLedger W (ys 0)).1,
      fun i => ((ternaryBivariateCoefficientLedger W (ys 0)).2 i).symm⟩

private theorem ternaryValueLastAxis (W : WeierstrassCurve A) (p q : A×A) :
    let f := ternarySemaevValue (W.map C) (mapSemaevPair C p) (mapSemaevPair C q) (X,1)
    f.natDegree ≤ 2 ∧ f.coeff 2 = ternarySemaevValue W p q (1,0) := by
  dsimp only
  rw [ternarySemaevValue_indeterminate]
  exact ⟨ternarySemaevPolynomial_degree _ _ _, by simp [ternarySemaevValue]⟩

private theorem ternaryAxisDegreeTop (W : WeierstrassCurve A) (z : Fin 3 → A×A) (i : Fin 3) :
    let f := recursiveSemaevAxis 1 W z i
    f.natDegree ≤ 2 ∧ f.coeff 2 = recursiveSemaev 1 W (Function.update z i (1,0)) := by
  dsimp only
  fin_cases i
  · let p := z 2
    let q := z 1
    change (ternarySemaevValue (W.map C) (X,1) (mapSemaevPair C q)
      (mapSemaevPair C p)).natDegree ≤ 2 ∧
      (ternarySemaevValue (W.map C) (X,1) (mapSemaevPair C q)
        (mapSemaevPair C p)).coeff 2 = ternarySemaevValue W (1,0) q p
    rw [ternaryValueSwapFirstLast _ (X,1), ternaryValueSwapFirstLast _ (1,0)]
    exact ternaryValueLastAxis W p q
  · let p := z 0
    let q := z 2
    change (ternarySemaevValue (W.map C) (mapSemaevPair C p) (X,1)
      (mapSemaevPair C q)).natDegree ≤ 2 ∧
      (ternarySemaevValue (W.map C) (mapSemaevPair C p) (X,1)
        (mapSemaevPair C q)).coeff 2 = ternarySemaevValue W p (1,0) q
    rw [ternarySemaevValue_swap_last _ _ (X,1), ternarySemaevValue_swap_last _ _ (1,0)]
    exact ternaryValueLastAxis W p q
  · exact ternaryValueLastAxis W (z 0) (z 1)

/-- At any input slot, the prescribed top coefficient is the projective
specialization at infinity. This theorem covers every arity at least 3. -/
theorem recursiveSemaevAxis_degree_and_infinity (n : ℕ) (positive : 0 < n)
    (W : WeierstrassCurve A) (z : Fin (n+2) → A×A) (axis : Fin (n+2)) :
    (recursiveSemaevAxis n W z axis).natDegree ≤ 2^n ∧
      (recursiveSemaevAxis n W z axis).coeff (2^n) =
        recursiveSemaev n W (Function.update z axis (1,0)) := by
  induction n generalizing A with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ternaryAxisDegreeTop W z axis
    | succ n =>
      let xs : Fin (n+2) → A×A := fun i => z (Fin.castAdd 2 i)
      let ys : Fin 2 → A×A := fun i => z (Fin.natAdd (n+2) i)
      have split : Fin.append xs ys = z := Fin.append_castAdd_natAdd
      rw [← split]
      induction axis using @Fin.addCases (n+2) 2 with
      | left i =>
        let f := recursiveSemaevSlice (n+1) (W.map C)
          (Function.update (fun j => mapSemaevPair C (xs j)) i (X,1))
        let fTop := recursiveSemaevSlice (n+1) W (Function.update xs i (1,0))
        let gTop := ternarySemaevPolynomial W (ys 0) (ys 1)
        have law : recursiveSemaevAxis (n+2) W (Fin.append xs ys) (Fin.castAdd 2 i) =
            f.resultant (gTop.map C) (2^(n+1)) 2 := by
          unfold recursiveSemaevAxis
          rw [mapAppend, updateAppendLeft, recursiveSemaev_append]
          rw [ternarySemaevPolynomial_map]
        have prev := ih (A := A[X]) (by omega) (W.map C)
          (Fin.snoc (fun j => mapSemaevPair C (xs j)) (X,1)) i.castSucc
        rw [← bivariateAxisSwap, sliceInfinityUpdate] at prev
        have fLedger := bivariateCoefficientLedger f (2^(n+1)) fTop prev.1 prev.2
        have gBound (j : ℕ) : ((gTop.map C).coeff j).natDegree ≤ 0 := by simp
        have gCoeff (j : ℕ) : gTop.coeff j = ((gTop.map C).coeff j).coeff 0 := by simp
        have led := resultantTopOfCoefficientBounds f (gTop.map C) fTop gTop
          (2^(n+1)) 2 (2^(n+1)) 0 fLedger.1 gBound fLedger.2 gCoeff
        simp only [mul_zero, zero_add, ← Nat.mul_comm (2^(n+1)) 2, ← pow_succ] at led
        rw [law, updateAppendLeft, recursiveSemaev_append]
        exact led
      | right j =>
        let yVar := Function.update (fun i => mapSemaevPair C (ys i)) j (X,1)
        let yTop := Function.update ys j (1,0)
        let fTop := recursiveSemaevSlice (n+1) W xs
        let g := ternarySemaevPolynomial (W.map C) (yVar 0) (yVar 1)
        let gTop := ternarySemaevPolynomial W (yTop 0) (yTop 1)
        have law : recursiveSemaevAxis (n+2) W (Fin.append xs ys) (Fin.natAdd (n+2) j) =
            (fTop.map C).resultant g (2^(n+1)) 2 := by
          unfold recursiveSemaevAxis
          rw [mapAppend, updateAppendRight, recursiveSemaev_append, recursiveSemaevSlice_map]
        have fBound (i : ℕ) : ((fTop.map C).coeff i).natDegree ≤ 0 := by simp
        have fCoeff (i : ℕ) : fTop.coeff i = ((fTop.map C).coeff i).coeff 0 := by simp
        have gLedger := ternaryRightAxisLedger W ys j
        have led := resultantTopOfCoefficientBounds (fTop.map C) g fTop gTop
          (2^(n+1)) 2 0 2 fBound gLedger.1 fCoeff gLedger.2
        simp only [mul_zero, add_zero, ← pow_succ] at led
        rw [law, updateAppendRight, recursiveSemaev_append]
        exact led

private theorem eraseSnocBeforeLast {T : Type*} {m : ℕ} (xs : Fin (m+1) → T) (x : T)
    (i : Fin (m+1)) :
    (fun j => Fin.snoc (α := fun _ => T) xs x (i.castSucc.succAbove j)) =
      Fin.snoc (α := fun _ => T) (fun k => xs (i.succAbove k)) x := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i), Fin.snoc_last, Fin.snoc_last]
  | cast j =>
    rw [Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem deleteHeadInAppend {T : Type*} {m : ℕ}
    (xs : Fin (m+1) → T) (ys : Fin 2 → T) (i : Fin (m+1)) :
    (fun j : Fin (m+2) => Fin.append xs ys ((Fin.castAdd 2 i).succAbove j)) =
      Fin.append (fun j => xs (i.succAbove j)) ys := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    have indices : (Fin.castAdd 2 i).succAbove (Fin.castAdd 2 j) =
        Fin.castAdd 2 (i.succAbove j) := by
      by_cases lt : j.castSucc < i
      · have higher : (Fin.castAdd 2 j).castSucc < Fin.castAdd 2 i := by
          simpa [Fin.lt_def] using lt
        rw [Fin.succAbove_of_castSucc_lt _ _ higher, Fin.succAbove_of_castSucc_lt _ _ lt]
        rfl
      · have ge : i ≤ j.castSucc := le_of_not_gt lt
        have higher : Fin.castAdd 2 i ≤ (Fin.castAdd 2 j).castSucc := by
          simpa [Fin.le_def] using ge
        rw [Fin.succAbove_of_le_castSucc _ _ higher, Fin.succAbove_of_le_castSucc _ _ ge]
        rfl
    rw [indices, Fin.append_left, Fin.append_left]
  | right j =>
    have higher : Fin.castAdd 2 i ≤ (Fin.natAdd m j).castSucc := by
      rw [Fin.le_def]
      simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd]
      omega
    have indices : (Fin.natAdd m j).succ = Fin.natAdd (m+1) j := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_natAdd]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ higher, indices, Fin.append_right, Fin.append_right]

private theorem deleteTailInAppend {T : Type*} {m : ℕ}
    (xs : Fin m → T) (ys : Fin 2 → T) (i : Fin 2) :
    (fun j : Fin (m+1) => Fin.append xs ys ((Fin.natAdd m i).succAbove j)) =
      Fin.snoc (α := fun _ => T) xs (ys (if i=0 then 1 else 0)) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    fin_cases i
    · change Fin.append xs ys ((Fin.natAdd m (0 : Fin 2)).succAbove (Fin.last m)) =
        Fin.snoc (α := fun _ => T) xs (ys 1) (Fin.last m)
      have higher : Fin.natAdd m (0 : Fin 2) ≤ (Fin.last m).castSucc := by
        simp [Fin.le_def]
      have indices : (Fin.last m).succ = Fin.natAdd m (1 : Fin 2) := by
        apply Fin.ext
        simp
      rw [Fin.succAbove_of_le_castSucc _ _ higher, indices, Fin.append_right, Fin.snoc_last]
    · change Fin.append xs ys ((Fin.natAdd m (1 : Fin 2)).succAbove (Fin.last m)) =
        Fin.snoc (α := fun _ => T) xs (ys 0) (Fin.last m)
      have higher : (Fin.last m).castSucc < Fin.natAdd m (1 : Fin 2) := by
        simp [Fin.lt_def]
      have indices : (Fin.last m).castSucc = Fin.natAdd m (0 : Fin 2) := by
        apply Fin.ext
        simp
      rw [Fin.succAbove_of_castSucc_lt _ _ higher, indices, Fin.append_right, Fin.snoc_last]
  | cast j =>
    have higher : j.castSucc.castSucc < Fin.natAdd m i := by
      rw [Fin.lt_def]
      simp only [Fin.val_castSucc, Fin.val_natAdd]
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ higher]
    have indices : j.castSucc.castSucc = Fin.castAdd 2 j := rfl
    rw [indices, Fin.append_left, Fin.snoc_castSucc]

private theorem paddedResultantSquareLeft [IsDomain A] (f g : A[X]) (m : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ 2) :
    (f^2).resultant g (m+m) 2 = (f.resultant g m 2)^2 := by
  by_cases zero : f = 0
  · subst f
    rw [zero_pow (by decide)]
    simp [Polynomial.resultant_zero_left]
  let k := m-f.natDegree
  have leftDegree : m+m = (f^2).natDegree+2*k := by
    rw [natDegree_pow]
    dsimp [k]
    omega
  have rightDegree : m = f.natDegree+k := by dsimp [k]; omega
  have left := resultant_add_left_deg (f^2) g (f^2).natDegree 2 (2*k) le_rfl
  have right := resultant_add_left_deg f g f.natDegree 2 k le_rfl
  have sign (j : ℕ) : (-1:A)^(2*j) = 1 := by rw [pow_mul]; simp
  rw [← leftDegree, sign, one_mul] at left
  rw [← rightDegree, sign, one_mul] at right
  have power := resultant_pow_left f g 2 2 (pow_ne_zero _ (leadingCoeff_ne_zero.mpr zero)) hg
  rw [left, right, power, mul_pow, ← pow_mul, Nat.mul_comm k 2]

/-- The same recursion agrees at arity three when split as a binary diagonal
equation and the ternary factor. The linear factor uses the fixed
projective degree even at infinity. -/
theorem ternaryAsBinaryResultant (W : WeierstrassCurve A)
    (x : Fin 1 → A×A) (ys : Fin 2 → A×A) (normalized : (x 0).2 = 1 ∨ x 0 = (1,0)) :
    recursiveSemaev 1 W (Fin.append x ys) =
      (recursiveSemaevSlice 0 W x).resultant
        (ternarySemaevPolynomial W (ys 0) (ys 1)) 1 2 := by
  let p := x 0
  let q := ys 0
  let r := ys 1
  let g := ternarySemaevPolynomial W q r
  have source : recursiveSemaev 1 W (Fin.append x ys) = ternarySemaevValue W q r p := by
    change ternarySemaevValue W p q r = _
    rw [ternaryValueSwapFirstLast, ternarySemaevValue_swap_last]
    rw [show ternarySemaevValue W r p q = ternarySemaevValue W q p r from
      ternaryValueSwapFirstLast W r p q]
    exact ternarySemaevValue_swap_last W q p r
  rw [source, recursiveSemaevSlice_zero]
  change ternarySemaevValue W q r p = (C p.1-C p.2*X).resultant g 1 2
  rcases normalized with finite | infinity
  · have pShape : p = (p.1,1) := Prod.ext rfl finite
    have fShape : C p.1-C p.2*X = C (-1) * (X-C p.1) := by
      change p.2 = 1 at finite
      simp [finite]
    rw [fShape, resultant_C_mul_left, resultant_X_sub_C_left _ _ _ (ternarySemaevPolynomial_degree _ _ _)]
    simp only [even_two, Even.neg_one_pow, one_mul]
    rw [pShape]
    simp [ternarySemaevValue, ternarySemaevPolynomial]
  · change p = (1,0) at infinity
    rw [infinity]
    change ternarySemaevValue W q r (1,0) = (C (1:A)-C (0:A)*X).resultant g 1 2
    rw [map_one, map_zero, zero_mul, sub_zero, resultant_one_left]
    simp [g, ternarySemaevValue]

/-- The affine and infinite representatives used for source evaluation. -/
def normalizedSemaevPair (p : A×A) : Prop := p.2 = 1 ∨ p = (1,0)

theorem normalizedSemaevPair_map {B : Type u} [CommRing B] (φ : A →+* B)
    {p : A×A} (normalized : normalizedSemaevPair p) : normalizedSemaevPair (mapSemaevPair φ p) := by
  rcases normalized with h | h
  · exact Or.inl (by simp [mapSemaevPair,h])
  · exact Or.inr (by simp [mapSemaevPair,h])

private theorem resultantAtNormalizedPairSquare (n : ℕ) (W : WeierstrassCurve A)
    (xs : Fin (n+1) → A×A) (p : A×A) (normalized : normalizedSemaevPair p) :
    (recursiveSemaevSlice n W xs).resultant (ternarySemaevPolynomial W p (1,0)) (2^n) 2 =
      (recursiveSemaev n W (Fin.snoc xs p))^2 := by
  rw [ternaryPolynomialAtInfinity]
  rcases normalized with h | h
  · have corr : (C p.1-C p.2*X)^2 = (X-C p.1)^2 := by
      rw [h,map_one,one_mul]
      ring
    rw [corr, resultant_X_sub_C_pow_right _ _ _ _ (recursiveSemaevSlice_degree_and_infinity n W xs).1]
    have sign : (-1 : A)^((2:ℕ)^n*2) = 1 := by
      rw [Nat.mul_comm, pow_mul]
      simp
    rw [sign, one_mul, recursiveSemaevSlice_eval]
    have same : (p.1,1) = p := Prod.ext rfl h.symm
    rw [same]
  · rw [h]
    change (recursiveSemaevSlice n W xs).resultant ((C (1:A)-C (0:A)*X)^2) _ _ = _
    rw [map_one, map_zero, zero_mul, sub_zero, one_pow, resultant_one_right,
      (recursiveSemaevSlice_degree_and_infinity n W xs).2]

private theorem ternaryInfinityValue (W : WeierstrassCurve A) (p q : A×A) :
    ternarySemaevValue W p q (1,0) = (p.1*q.2-p.2*q.1)^2 := by
  simp [ternarySemaevValue,ternaryLeading]

private theorem ternaryInfinityFace (W : WeierstrassCurve A) (z : Fin 3→A×A) (axis : Fin 3) :
    recursiveSemaev 1 W (Function.update z axis (1,0)) =
      (recursiveSemaev 0 W (fun j => z (axis.succAbove j)))^2 := by
  fin_cases axis
  · change ternarySemaevValue W (1,0) (z 1) (z 2) =
      ((z 1).1*(z 2).2-(z 1).2*(z 2).1)^2
    rw [ternaryValueSwapFirstLast, ternaryInfinityValue]
    ring
  · change ternarySemaevValue W (z 0) (1,0) (z 2) =
      ((z 0).1*(z 2).2-(z 0).2*(z 2).1)^2
    rw [ternarySemaevValue_swap_last, ternaryInfinityValue]
  · exact ternaryInfinityValue W (z 0) (z 1)

/-- Sending any input to infinity gives the square of the normalized
source with that input removed. This is an equality of the polynomial
law, so it applies at repeated abscissas and other specialized inputs. -/
theorem recursiveSemaevInfinityFace [IsDomain A] (n : ℕ)
    (W : WeierstrassCurve A) (z : Fin (n+3)→A×A) (axis : Fin (n+3))
    (normal : ∀ i, normalizedSemaevPair (z i)) :
    recursiveSemaev (n+1) W (Function.update z axis (1,0)) =
      (recursiveSemaev n W (fun j => z (axis.succAbove j)))^2 := by
  induction n generalizing A with
    | zero => exact ternaryInfinityFace W z axis
    | succ n ih =>
      let xs : Fin (n+2)→A×A := fun i => z (Fin.castAdd 2 i)
      let ys : Fin 2→A×A := fun i => z (Fin.natAdd (n+2) i)
      have split : Fin.append xs ys = z := Fin.append_castAdd_natAdd
      rw [← split]
      induction axis using @Fin.addCases (n+2) 2 with
      | left i =>
        let xs' : Fin (n+1)→A×A := fun j => xs (i.succAbove j)
        have normalized : ∀ j, normalizedSemaevPair (Fin.snoc
            (α := fun _ => A[X]×A[X]) (fun k => mapSemaevPair C (xs k)) (X,1) j) := by
          intro j
          induction j using Fin.lastCases with
          | last => rw [Fin.snoc_last]; exact Or.inl rfl
          | cast j =>
            rw [Fin.snoc_castSucc]
            exact normalizedSemaevPair_map C (normal (Fin.castAdd 2 j))
        have sourceSquare :
            recursiveSemaevSlice (n+1) W (Function.update xs i (1,0)) =
              (recursiveSemaevSlice n W xs')^2 := by
          rw [← sliceInfinityUpdate]
          rw [ih (A := A[X]) (W.map C) _ i.castSucc normalized]
          rw [eraseSnocBeforeLast]
          rfl
        rw [updateAppendLeft, recursiveSemaev_append, sourceSquare]
        have pad : (2:ℕ)^(n+1) = 2^n+2^n := by rw [pow_succ,Nat.mul_two]
        have power := paddedResultantSquareLeft (recursiveSemaevSlice n W xs')
          (ternarySemaevPolynomial W (ys 0) (ys 1)) (2^n)
          (recursiveSemaevSlice_degree_and_infinity n W xs').1
          (ternarySemaevPolynomial_degree _ _ _)
        rw [pad, power, deleteHeadInAppend]
        congr 1
        cases n with
        | zero =>
          exact (ternaryAsBinaryResultant W xs' ys (normal (Fin.castAdd 2 (i.succAbove 0)))).symm
        | succ n =>
          exact (recursiveSemaev_append n W xs' ys).symm
      | right j =>
        let other : Fin 2 := if j=0 then 1 else 0
        have shape : ternarySemaevPolynomial W (Function.update ys j (1,0) 0)
            (Function.update ys j (1,0) 1) =
          ternarySemaevPolynomial W (ys other) (1,0) := by
          fin_cases j
          · exact ternaryPolynomialComm _ _ _
          · rfl
        rw [updateAppendRight, recursiveSemaev_append, shape, deleteTailInAppend]
        exact resultantAtNormalizedPairSquare (n+1) W xs (ys other)
          (normal (Fin.natAdd (n+2) other))

/-- The highest coefficient in any axis is the square of the source in
the remaining axes. -/
theorem recursiveSemaevAxis_top_eq_square [IsDomain A] (n : ℕ)
    (W : WeierstrassCurve A) (z : Fin (n+3)→A×A) (axis : Fin (n+3))
    (normal : ∀ i, normalizedSemaevPair (z i)) :
    (recursiveSemaevAxis (n+1) W z axis).coeff (2^(n+1)) =
      (recursiveSemaev n W (fun j => z (axis.succAbove j)))^2 :=
  ((recursiveSemaevAxis_degree_and_infinity (n+1) (by omega) W z axis).2).trans
    (recursiveSemaevInfinityFace n W z axis normal)

/-- Isolate a specified variable of a multivariate polynomial and put
the other variables in its coefficient ring. -/
noncomputable def splitSemaevAxisHom {r : ℕ} (axis : Fin r) :
    MvPolynomial (Fin r) A →ₐ[A] (MvPolynomial {j : Fin r // j ≠ axis} A)[X] :=
  (MvPolynomial.optionEquivLeft A {j : Fin r // j ≠ axis}).toAlgHom.comp
    (MvPolynomial.rename (Equiv.optionSubtypeNe axis).symm)

private theorem splitSemaevAxisHom_X {r : ℕ} (axis j : Fin r) :
    splitSemaevAxisHom (A := A) axis (MvPolynomial.X j) =
      if h : j=axis then X else C (MvPolynomial.X ⟨j,h⟩) := by
  unfold splitSemaevAxisHom
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, Equiv.optionSubtypeNe_symm_apply]
  split_ifs <;> simp

private theorem splitSemaevAxisHom_C {r : ℕ} (axis : Fin r) (a : A) :
    splitSemaevAxisHom axis (MvPolynomial.C a) = C (MvPolynomial.C a) := by
  simp [splitSemaevAxisHom]

/-- The tuple of the variables in the unsplit coefficient ring. The
dummy value on the selected axis is replaced before evaluation. -/
noncomputable def splitSemaevAxisInputs {r : ℕ} (axis : Fin r) :
    Fin r → (MvPolynomial {j : Fin r // j ≠ axis} A) ×
      (MvPolynomial {j : Fin r // j ≠ axis} A) :=
  fun j => (if h : j=axis then 0 else MvPolynomial.X ⟨j,h⟩,1)

theorem recursiveSemaevAffine_split_eq_axis (n : ℕ) (W : WeierstrassCurve A)
    (axis : Fin (n+2)) :
    splitSemaevAxisHom axis (recursiveSemaevAffine n W) =
      recursiveSemaevAxis n (W.map MvPolynomial.C) (splitSemaevAxisInputs axis) axis := by
  unfold recursiveSemaevAffine recursiveSemaevAxis
  change (splitSemaevAxisHom axis).toRingHom
    (recursiveSemaev n (W.map MvPolynomial.C) _) = _
  rw [recursiveSemaev_map]
  congr 1
  · ext <;> simp
  · funext j
    by_cases h : j=axis
    · subst j
      simp [mapSemaevPair, splitSemaevAxisHom_X]
    · simp [mapSemaevPair, splitSemaevAxisHom_X, splitSemaevAxisInputs, h]

/-- The concrete multivariate polynomial satisfies the degree bound
in each coordinate. -/
theorem recursiveSemaevAffine_degreeOf_le (n : ℕ) (positive : 0<n)
    (W : WeierstrassCurve A) (axis : Fin (n+2)) :
    (recursiveSemaevAffine n W).degreeOf axis ≤ 2^n := by
  rw [MvPolynomial.degreeOf_eq_natDegree]
  change (splitSemaevAxisHom axis (recursiveSemaevAffine n W)).natDegree ≤ _
  rw [recursiveSemaevAffine_split_eq_axis]
  exact (recursiveSemaevAxis_degree_and_infinity n positive _ _ _).1

/-- Enumerate the variables remaining after deleting an axis, in their
original order. -/
noncomputable def remainingSemaevAxes {m : ℕ} (axis : Fin (m+1)) :
    Fin m ≃ {j : Fin (m+1) // j ≠ axis} :=
  Equiv.ofBijective (fun i => ⟨axis.succAbove i, axis.succAbove_ne i⟩)
    ⟨fun i j equal => Fin.succAbove_right_injective (congrArg Subtype.val equal),
      fun j => by
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq j.property
        exact ⟨i, Subtype.ext hi⟩⟩

theorem recursiveSemaevAt_zero (W : WeierstrassCurve A) (t : A) :
    recursiveSemaevAt 0 W t =
      MvPolynomial.X (0 : Fin 1) - MvPolynomial.C t := by
  rw [recursiveSemaevAt_eq_law]
  change MvPolynomial.X (0 : Fin 1)*1-1*MvPolynomial.C t = _
  rw [mul_one,one_mul]

theorem recursiveSemaevAt_split_eq_axis (n : ℕ) (W : WeierstrassCurve A) (t : A)
    (axis : Fin (n+1)) :
    splitSemaevAxisHom axis (recursiveSemaevAt n W t) =
      recursiveSemaevAxis n (W.map MvPolynomial.C)
        (Fin.snoc (splitSemaevAxisInputs axis) (MvPolynomial.C t,1)) axis.castSucc := by
  rw [recursiveSemaevAt_eq_law]
  unfold recursiveSemaevAxis
  change (splitSemaevAxisHom axis).toRingHom
    (recursiveSemaev n (W.map MvPolynomial.C) _) = _
  rw [recursiveSemaev_map]
  congr 1
  · ext <;> simp
  · funext j
    induction j using Fin.lastCases with
    | last =>
      rw [Function.update_of_ne (Fin.castSucc_ne_last axis).symm]
      simp [mapSemaevPair]
    | cast j =>
      by_cases eq : j=axis
      · subst j
        simp [mapSemaevPair, splitSemaevAxisHom_X]
      · have ne : j.castSucc ≠ axis.castSucc :=
          fun h => eq (Fin.castSucc_injective _ h)
        simp [mapSemaevPair, splitSemaevAxisHom_X, splitSemaevAxisInputs, eq, ne]

theorem recursiveSemaevAt_degreeOf_le [Nontrivial A] (n : ℕ) (W : WeierstrassCurve A)
    (t : A) (axis : Fin (n+1)) : (recursiveSemaevAt n W t).degreeOf axis ≤ 2^n := by
  cases n with
  | zero =>
    have axisZero : axis = (0 : Fin 1) := by
      apply Fin.ext
      have h := axis.isLt
      change axis.val = 0
      omega
    rw [axisZero, recursiveSemaevAt_zero]
    have shape : (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C t) =
        MvPolynomial.X 0 + MvPolynomial.C (-t) := by simp [sub_eq_add_neg]
    rw [shape]
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans
      (by rw [MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_C]; simp)
  | succ n =>
    rw [MvPolynomial.degreeOf_eq_natDegree]
    change (splitSemaevAxisHom axis (recursiveSemaevAt (n+1) W t)).natDegree ≤ _
    rw [recursiveSemaevAt_split_eq_axis]
    exact (recursiveSemaevAxis_degree_and_infinity (n+1) (by omega) _ _ _).1

/-- The top coefficient after isolating any variable of a finite
target-specialized system is exactly the square of the smaller system. -/
theorem recursiveSemaevAt_axis_top [IsDomain A] (n : ℕ) (W : WeierstrassCurve A)
    (t : A) (axis : Fin (n+2)) :
    (splitSemaevAxisHom axis (recursiveSemaevAt (n+1) W t)).coeff (2^(n+1)) =
      (MvPolynomial.rename (remainingSemaevAxes axis) (recursiveSemaevAt n W t))^2 := by
  rw [recursiveSemaevAt_split_eq_axis]
  have normal : ∀ j, normalizedSemaevPair (Fin.snoc (α := fun _ =>
      MvPolynomial {i : Fin (n+2) // i ≠ axis} A × MvPolynomial {i : Fin (n+2) // i ≠ axis} A)
      (splitSemaevAxisInputs axis) (MvPolynomial.C t,1) j) := by
    intro j
    induction j using Fin.lastCases <;> simp [normalizedSemaevPair, splitSemaevAxisInputs]
  rw [recursiveSemaevAxis_top_eq_square _ _ _ _ normal, eraseSnocBeforeLast]
  congr 1
  rw [recursiveSemaevAt_eq_law]
  change recursiveSemaev n _ _ =
    (MvPolynomial.rename (remainingSemaevAxes axis)).toRingHom (recursiveSemaev n _ _)
  rw [recursiveSemaev_map]
  congr 1
  · ext <;> simp
  · funext j
    induction j using Fin.lastCases with
    | last => simp [mapSemaevPair]
    | cast j =>
      simp [mapSemaevPair, splitSemaevAxisInputs, remainingSemaevAxes, Fin.succAbove_ne]
      apply Subtype.ext
      rfl

/-- Repeated leading-face extraction doubles the power at each deletion. -/
theorem recursiveSemaevAt_power_axis_top [IsDomain A] (n m : ℕ) (W : WeierstrassCurve A)
    (t : A) (axis : Fin (n+2)) :
    (splitSemaevAxisHom axis ((recursiveSemaevAt (n+1) W t)^m)).coeff (m*2^(n+1)) =
      MvPolynomial.rename (remainingSemaevAxes axis) ((recursiveSemaevAt n W t)^(2*m)) := by
  have degree : (splitSemaevAxisHom axis (recursiveSemaevAt (n+1) W t)).natDegree ≤ 2^(n+1) := by
    rw [recursiveSemaevAt_split_eq_axis]
    exact (recursiveSemaevAxis_degree_and_infinity (n+1) (by omega) _ _ _).1
  rw [map_pow, coeff_pow_of_natDegree_le degree, recursiveSemaevAt_axis_top]
  rw [map_pow, pow_mul]

/-- The exponent vector whose entries are all the given value. -/
noncomputable def semaevUniformExponent (I : Type*) [Finite I] (d : ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => d)

@[simp] theorem semaevUniformExponent_apply {I : Type*} [Finite I] (d : ℕ) (i : I) :
    semaevUniformExponent I d i = d := by
  change Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm (fun _ : I => d)) i = d
  rw [Equiv.apply_symm_apply]

private theorem mapSemaevUniformExponent {I J : Type*} [Finite I] [Finite J] (e : I ≃ J) (d : ℕ) :
    (semaevUniformExponent I d).mapDomain e = semaevUniformExponent J d := by
  ext j
  simp [Finsupp.mapDomain_equiv_apply]

private theorem splitSemaevAxis_uniformCoeff {r : ℕ} (axis : Fin r)
    (p : MvPolynomial (Fin r) A) (d : ℕ) :
    ((splitSemaevAxisHom axis p).coeff d).coeff
      (semaevUniformExponent {j : Fin r // j ≠ axis} d) =
      p.coeff (semaevUniformExponent (Fin r) d) := by
  let I := {j : Fin r // j ≠ axis}
  let e := (Equiv.optionSubtypeNe axis).symm
  let data := semaevUniformExponent (Option I) d
  have drop : data.some = semaevUniformExponent I d := by
    ext j
    simp [data,Finsupp.some_apply]
  have top : data none = d := semaevUniformExponent_apply _ _
  change (((MvPolynomial.optionEquivLeft A I) (MvPolynomial.rename e p)).coeff d).coeff _ = _
  rw [← drop, ← top, MvPolynomial.optionEquivLeft_coeff_some_coeff_none]
  change (MvPolynomial.rename e p).coeff (semaevUniformExponent (Option I) d) = _
  rw [← mapSemaevUniformExponent e d, MvPolynomial.coeff_rename_mapDomain _ e.injective]
  rw [top]

private theorem mvPolynomialSquare_topBox {I : Type*} [Finite I]
    (p : MvPolynomial I A) (d : ℕ) (bound : ∀ i, p.degreeOf i ≤ d) :
    (p^2).coeff (semaevUniformExponent I (2*d)) =
      (p.coeff (semaevUniformExponent I d))^2 := by
  classical
  let b := semaevUniformExponent I d
  have shape : semaevUniformExponent I (2*d) = b+b := by
    ext i
    simp [b,two_mul]
  rw [shape,pow_two,MvPolynomial.coeff_mul,pow_two]
  apply Finset.sum_eq_single (b,b)
  · rintro ⟨u,v⟩ mem different
    by_cases hu : p.coeff u = 0
    · simp [hu]
    by_cases hv : p.coeff v = 0
    · simp [hv]
    exfalso
    apply different
    have sum := Finset.mem_antidiagonal.mp mem
    have each (i : I) : u i = d ∧ v i = d := by
      have leU := (MvPolynomial.degreeOf_le_iff.mp (bound i)) u (MvPolynomial.mem_support_iff.mpr hu)
      have leV := (MvPolynomial.degreeOf_le_iff.mp (bound i)) v (MvPolynomial.mem_support_iff.mpr hv)
      have total := congrArg (fun z : I →₀ ℕ => z i) sum
      simp only [Finsupp.add_apply,b,semaevUniformExponent_apply] at total
      omega
    exact Prod.ext (Finsupp.ext fun i => (each i).1) (Finsupp.ext fun i => (each i).2)
  · intro absent
    exact (absent (Finset.mem_antidiagonal.mpr rfl)).elim

/-- The coefficient of the monomial with full prescribed degree in
every summand is 1, for every finite target. -/
theorem recursiveSemaevAt_topCoefficient [IsDomain A] (n : ℕ)
    (W : WeierstrassCurve A) (t : A) :
    (recursiveSemaevAt n W t).coeff (semaevUniformExponent (Fin (n+1)) (2^n)) = 1 := by
  induction n with
  | zero =>
    rw [recursiveSemaevAt_zero]
    change (MvPolynomial.X (0 : Fin 1)-MvPolynomial.C t).coeff
      (semaevUniformExponent (Fin 1) 1) = 1
    have shape : Finsupp.single (0 : Fin 1) 1 = semaevUniformExponent (Fin 1) 1 := by
      apply Finsupp.ext
      intro i
      have h : i = (0 : Fin 1) := by
        apply Fin.ext
        have hi := i.isLt
        change i.val = 0
        omega
      subst i
      simp
    have nonzero : (0 : Fin 1 →₀ ℕ) ≠ semaevUniformExponent (Fin 1) 1 := by
      intro h
      have a := congrArg (fun e : Fin 1 →₀ ℕ => e 0) h
      simp at a
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, shape, nonzero]
  | succ n ih =>
    let axis : Fin (n+2) := 0
    let e := remainingSemaevAxes axis
    let p := MvPolynomial.rename e (recursiveSemaevAt n W t)
    rw [← splitSemaevAxis_uniformCoeff axis, recursiveSemaevAt_axis_top]
    change (p^2).coeff (semaevUniformExponent _ (2^(n+1))) = 1
    have bound (j : {i : Fin (n+2) // i ≠ axis}) : p.degreeOf j ≤ 2^n := by
      obtain ⟨k,rfl⟩ := e.surjective j
      exact (MvPolynomial.degreeOf_rename_of_injective e.injective k).trans_le
        (recursiveSemaevAt_degreeOf_le n W t k)
    have power : (2:ℕ)^(n+1) = 2*(2^n) := by rw [pow_succ, Nat.mul_comm]
    rw [power, mvPolynomialSquare_topBox p (2^n) bound]
    change ((MvPolynomial.rename e (recursiveSemaevAt n W t)).coeff
      (semaevUniformExponent _ (2^n)))^2 = 1
    rw [← mapSemaevUniformExponent e, MvPolynomial.coeff_rename_mapDomain _ e.injective, ih, one_pow]

/-- The concrete source with r summands has total degree r times its
prescribed individual degree. -/
theorem recursiveSemaevAt_totalDegree [IsDomain A] (n : ℕ) (W : WeierstrassCurve A) (t : A) :
    (recursiveSemaevAt n W t).totalDegree = (n+1)*2^n := by
  classical
  let p := recursiveSemaevAt n W t
  have degreeSum (e : Fin (n+1) →₀ ℕ) :
      (e.sum fun _ k => k) = ∑ i, e i := Finsupp.sum_fintype e _ (fun _ => rfl)
  apply le_antisymm
  · unfold MvPolynomial.totalDegree
    apply Finset.sup_le_iff.mpr
    intro e he
    rw [degreeSum]
    exact (Finset.sum_le_sum fun i _ =>
      (MvPolynomial.degreeOf_le_iff.mp (recursiveSemaevAt_degreeOf_le n W t i)) e he).trans
      (by simp)
  · let e := semaevUniformExponent (Fin (n+1)) (2^n)
    have he : e ∈ p.support := MvPolynomial.mem_support_iff.mpr (by
      change (recursiveSemaevAt n W t).coeff e ≠ 0
      rw [recursiveSemaevAt_topCoefficient]
      exact one_ne_zero)
    have size : (e.sum fun _ k => k) = (n+1)*2^n := by
      rw [degreeSum]
      simp [e]
    rw [← size]
    exact Finset.le_sup (f := fun (u : Fin (n+1) →₀ ℕ) => u.sum fun _ k => k) he

theorem recursiveSemaevAt_degreeOf [IsDomain A] (n : ℕ) (W : WeierstrassCurve A) (t : A)
    (axis : Fin (n+1)) : (recursiveSemaevAt n W t).degreeOf axis = 2^n := by
  apply le_antisymm (recursiveSemaevAt_degreeOf_le n W t axis)
  have he : semaevUniformExponent (Fin (n+1)) (2^n) ∈ (recursiveSemaevAt n W t).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [recursiveSemaevAt_topCoefficient]; exact one_ne_zero)
  simpa only [semaevUniformExponent_apply] using MvPolynomial.le_degreeOf_of_mem_support axis he

/-- The highest homogeneous part consists of the one full-degree
monomial, with unit coefficient. -/
theorem recursiveSemaevAt_highestHomogeneous [IsDomain A] (n : ℕ)
    (W : WeierstrassCurve A) (t : A) :
    MvPolynomial.homogeneousComponent ((n+1)*2^n) (recursiveSemaevAt n W t) =
      MvPolynomial.monomial (semaevUniformExponent (Fin (n+1)) (2^n)) 1 := by
  classical
  let b := semaevUniformExponent (Fin (n+1)) (2^n)
  let p := recursiveSemaevAt n W t
  apply MvPolynomial.ext
  intro e
  change (MvPolynomial.homogeneousComponent ((n+1)*2^n) p).coeff e =
    (MvPolynomial.monomial b 1).coeff e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
  by_cases equal : e=b
  · subst e
    have size : b.degree = (n+1)*2^n := by rw [Finsupp.degree_eq_sum]; simp [b]
    rw [size, ite_eq_left rfl, ite_eq_left rfl]
    exact recursiveSemaevAt_topCoefficient n W t
  · rw [ite_eq_right (Ne.symm equal)]
    by_cases zero : p.coeff e=0
    · simp [zero]
    · have box (i : Fin (n+1)) : e i ≤ 2^n :=
        (MvPolynomial.degreeOf_le_iff.mp (recursiveSemaevAt_degreeOf_le n W t i)) e
          (MvPolynomial.mem_support_iff.mpr zero)
      have someStrict : ∃ i, e i < 2^n := by
        by_contra! all
        apply equal
        exact Finsupp.ext fun i => (le_antisymm (box i) (all i)).trans (semaevUniformExponent_apply _ _).symm
      obtain ⟨i, hi⟩ := someStrict
      have strict : (∑ j, e j) < ∑ _j : Fin (n+1), (2:ℕ)^n :=
        Finset.sum_lt_sum (fun j _ => box j) ⟨i,Finset.mem_univ _,hi⟩
      have smaller : e.degree < (n+1)*2^n := by
        rw [Finsupp.degree_eq_sum]
        simpa using strict
      rw [ite_eq_right (ne_of_lt smaller)]

end SemaevLastFall
