module

public import SemaevSource
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Tactic.Ring

/-!
# The normalized Semaev summation polynomials

The law in projective pairs uses the fixed-size Sylvester determinant.
Its affine evaluation on independent variables gives the concrete source.
-/

@[expose] public section

namespace SemaevLastFall

open Polynomial WeierstrassCurve

universe u

section PolynomialLaw

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Apply a coefficient map to the two coordinates of a homogeneous pair. -/
def mapSemaevPair (φ : A →+* B) (p : A × A) : B × B :=
  (φ p.1, φ p.2)

@[simp] theorem mapSemaevPair_comp {C : Type u} [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (p : A × A) :
    mapSemaevPair ψ (mapSemaevPair φ p) = mapSemaevPair (ψ.comp φ) p := rfl

def ternaryConstant (W : WeierstrassCurve A) (p q : A × A) : A :=
  let s := p.1*q.1
  let t := p.1*q.2+p.2*q.1
  let v := p.2*q.2
  s^2-W.b₄*s*v-W.b₆*t*v-W.b₈*v^2

def ternaryLinear (W : WeierstrassCurve A) (p q : A × A) : A :=
  let s := p.1*q.1
  let t := p.1*q.2+p.2*q.1
  let v := p.2*q.2
  2*t*s+W.b₂*s*v+W.b₄*t*v+W.b₆*v^2

def ternaryLeading (p q : A × A) : A :=
  (p.1*q.2-p.2*q.1)^2

/-- The normalized third summation polynomial in homogeneous coordinates. -/
def ternarySemaevValue (W : WeierstrassCurve A) (p q r : A × A) : A :=
  ternaryLeading p q * r.1^2 - ternaryLinear W p q * r.1*r.2 +
    ternaryConstant W p q * r.2^2

/-- The same ternary law viewed as an affine polynomial in the last slot. -/
noncomputable def ternarySemaevPolynomial (W : WeierstrassCurve A) (p q : A × A) : A[X] :=
  C (ternaryLeading p q)*X^2 - C (ternaryLinear W p q)*X +
    C (ternaryConstant W p q)

@[simp] theorem ternarySemaevValue_map (φ : A →+* B) (W : WeierstrassCurve A)
    (p q r : A × A) :
    φ (ternarySemaevValue W p q r) = ternarySemaevValue (W.map φ)
      (mapSemaevPair φ p) (mapSemaevPair φ q) (mapSemaevPair φ r) := by
  simp [ternarySemaevValue, ternaryLeading, ternaryLinear, ternaryConstant, mapSemaevPair, map_ofNat]

@[simp] theorem ternarySemaevPolynomial_map (φ : A →+* B) (W : WeierstrassCurve A)
    (p q : A × A) :
    (ternarySemaevPolynomial W p q).map φ = ternarySemaevPolynomial (W.map φ)
      (mapSemaevPair φ p) (mapSemaevPair φ q) := by
  simp [ternarySemaevPolynomial, ternaryLeading, ternaryLinear, ternaryConstant, mapSemaevPair, map_ofNat]

theorem ternarySemaevValue_indeterminate (W : WeierstrassCurve A) (p q : A × A) :
    ternarySemaevValue (W.map C) (mapSemaevPair C p) (mapSemaevPair C q) (X,1) =
      ternarySemaevPolynomial W p q := by
  simp [ternarySemaevValue, ternarySemaevPolynomial, ternaryLeading, ternaryLinear,
    ternaryConstant, mapSemaevPair, map_ofNat]

theorem ternarySemaevValue_swap_last (W : WeierstrassCurve A) (p q r : A × A) :
    ternarySemaevValue W p q r = ternarySemaevValue W p r q := by
  simp only [ternarySemaevValue, ternaryLeading, ternaryLinear, ternaryConstant]
  ring

theorem ternarySemaevPolynomial_degree (W : WeierstrassCurve A) (p q : A × A) :
    (ternarySemaevPolynomial W p q).natDegree ≤ 2 := by
  unfold ternarySemaevPolynomial
  refine (natDegree_add_le_of_le (m := 2) (n := 2) ?_ ?_).trans (by simp)
  · refine (natDegree_sub_le_of_le (m := 2) (n := 1) ?_ ?_).trans (by decide)
    · exact natDegree_C_mul_X_pow_le _ _
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le (R := A) _ 1
  · simp

@[simp] theorem ternarySemaevPolynomial_coeff_two (W : WeierstrassCurve A) (p q : A × A) :
    (ternarySemaevPolynomial W p q).coeff 2 = ternaryLeading p q := by
  simp [ternarySemaevPolynomial]

/-- The degree index n means arity n+2. Each recursive resultant uses
the two prescribed degrees even when a specialization drops degree. -/
noncomputable def recursiveSemaev : (n : ℕ) → {R : Type u} → [CommRing R] →
    WeierstrassCurve R → (Fin (n+2) → R × R) → R
  | 0, _, _, _, z => (z 0).1 * (z 1).2 - (z 0).2 * (z 1).1
  | 1, _, _, W, z => ternarySemaevValue W (z 0) (z 1) (z 2)
  | n+2, _, _, W, z =>
    let f := recursiveSemaev (n+1) (W.map C)
      (Fin.snoc (fun i : Fin (n+2) => mapSemaevPair C (z (Fin.castAdd 2 i))) (X,1))
    let g := ternarySemaevPolynomial W (z (Fin.natAdd (n+2) (0 : Fin 2)))
      (z (Fin.natAdd (n+2) (1 : Fin 2)))
    f.resultant g (2^(n+1)) 2

/-- Leave the last affine abscissa as a variable. -/
noncomputable def recursiveSemaevSlice (n : ℕ) (W : WeierstrassCurve A)
    (z : Fin (n+1) → A × A) : A[X] :=
  recursiveSemaev n (W.map C) (Fin.snoc (fun i => mapSemaevPair C (z i)) (X,1))

/-- The concrete normalized affine polynomial in independent variables. -/
noncomputable def recursiveSemaevAffine (n : ℕ) (W : WeierstrassCurve A) :
    MvPolynomial (Fin (n+2)) A :=
  recursiveSemaev n (W.map MvPolynomial.C) (fun i => (MvPolynomial.X i,1))

theorem recursiveSemaev_step (n : ℕ) (W : WeierstrassCurve A) (z : Fin (n+4) → A×A) :
    recursiveSemaev (n+2) W z =
      (recursiveSemaevSlice (n+1) W (fun i => z (Fin.castAdd 2 i))).resultant
        (ternarySemaevPolynomial W (z (Fin.natAdd (n+2) (0 : Fin 2)))
          (z (Fin.natAdd (n+2) (1 : Fin 2)))) (2^(n+1)) 2 := by
  rw [recursiveSemaev]
  rfl

private theorem sliceCurveMap (φ : A →+* B) (W : WeierstrassCurve A) :
    (W.map Polynomial.C).map (Polynomial.mapRingHom φ) = (W.map φ).map Polynomial.C := by
  ext <;> simp

private theorem slicePairMap {n : ℕ} (φ : A →+* B) (z : Fin n → A×A) :
    (fun i => mapSemaevPair (Polynomial.mapRingHom φ)
      (Fin.snoc (α := fun _ => A[X]×A[X]) (fun j => mapSemaevPair C (z j)) (X,1) i)) =
      Fin.snoc (α := fun _ => B[X]×B[X])
        (fun j => mapSemaevPair C (mapSemaevPair φ (z j))) (X,1) := by
  funext i
  induction i using Fin.lastCases <;>
    simp [mapSemaevPair]

/-- The fixed recursion commutes with any homomorphism on its coefficients
and inputs. This includes all field and parameter specializations. -/
theorem recursiveSemaev_map (n : ℕ) (φ : A →+* B) (W : WeierstrassCurve A)
    (z : Fin (n+2) → A×A) :
    φ (recursiveSemaev n W z) = recursiveSemaev n (W.map φ) (fun i => mapSemaevPair φ (z i)) := by
  induction n generalizing A B with
  | zero => simp [recursiveSemaev, mapSemaevPair]
  | succ n ih =>
    cases n with
    | zero => simp [recursiveSemaev]
    | succ n =>
      rw [recursiveSemaev_step, recursiveSemaev_step, ← resultant_map_map, ternarySemaevPolynomial_map]
      congr 1
      change Polynomial.mapRingHom φ (recursiveSemaev (n+1) (W.map C) _) =
        recursiveSemaev (n+1) ((W.map φ).map C) _
      rw [ih (Polynomial.mapRingHom φ), sliceCurveMap, slicePairMap]

theorem recursiveSemaevSlice_map (n : ℕ) (φ : A →+* B) (W : WeierstrassCurve A)
    (z : Fin (n+1) → A×A) :
    (recursiveSemaevSlice n W z).map φ =
      recursiveSemaevSlice n (W.map φ) (fun i => mapSemaevPair φ (z i)) := by
  change Polynomial.mapRingHom φ (recursiveSemaev n (W.map C) _) =
    recursiveSemaev n ((W.map φ).map C) _
  rw [recursiveSemaev_map, sliceCurveMap, slicePairMap]

/-- The concrete multivariate polynomial and its projective evaluator
agree on affine arguments. -/
theorem recursiveSemaevAffine_eval (n : ℕ) (W : WeierstrassCurve A) (x : Fin (n+2) → A) :
    MvPolynomial.eval x (recursiveSemaevAffine n W) =
      recursiveSemaev n W (fun i => (x i,1)) := by
  change MvPolynomial.eval x (recursiveSemaev n (W.map MvPolynomial.C) _) = _
  rw [recursiveSemaev_map]
  congr 1
  · ext <;> simp
  · funext i
    simp [mapSemaevPair]

theorem recursiveSemaevAffine_map (n : ℕ) (φ : A →+* B) (W : WeierstrassCurve A) :
    MvPolynomial.map φ (recursiveSemaevAffine n W) = recursiveSemaevAffine n (W.map φ) := by
  unfold recursiveSemaevAffine
  rw [recursiveSemaev_map]
  congr 1
  · ext <;> simp
  · funext i
    simp [mapSemaevPair]

/-- Specialize the final input to a fixed affine target. -/
noncomputable def recursiveSemaevAt (n : ℕ) (W : WeierstrassCurve A) (t : A) :
    MvPolynomial (Fin (n+1)) A :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.snoc (α := fun _ => MvPolynomial (Fin (n+1)) A) MvPolynomial.X (MvPolynomial.C t))
    (recursiveSemaevAffine n W)

theorem recursiveSemaevAt_eval (n : ℕ) (W : WeierstrassCurve A) (t : A)
    (x : Fin (n+1) → A) :
    MvPolynomial.eval x (recursiveSemaevAt n W t) =
      MvPolynomial.eval (Fin.snoc (α := fun _ => A) x t) (recursiveSemaevAffine n W) := by
  unfold recursiveSemaevAt
  rw [MvPolynomial.map_eval₂Hom]
  congr 2
  · ext a
    simp
  · funext i
    induction i using Fin.lastCases <;> simp

/-- Equivalently, specialize the target in the recursive polynomial law
before evaluating the input variables. -/
theorem recursiveSemaevAt_eq_law (n : ℕ) (W : WeierstrassCurve A) (t : A) :
    recursiveSemaevAt n W t =
      recursiveSemaev n (W.map MvPolynomial.C)
        (Fin.snoc (α := fun _ => MvPolynomial (Fin (n+1)) A × MvPolynomial (Fin (n+1)) A)
          (fun j => (MvPolynomial.X j,1)) (MvPolynomial.C t,1)) := by
  unfold recursiveSemaevAt recursiveSemaevAffine
  rw [recursiveSemaev_map]
  congr 1
  · ext <;> simp
  · funext i
    induction i using Fin.lastCases <;> simp [mapSemaevPair,MvPolynomial.eval₂Hom_X']

theorem recursiveSemaevAt_eval_law (n : ℕ) (W : WeierstrassCurve A) (t : A)
    (x : Fin (n+1) → A) :
    MvPolynomial.eval x (recursiveSemaevAt n W t) =
      recursiveSemaev n W (Fin.snoc (α := fun _ => A×A) (fun i => (x i,1)) (t,1)) := by
  rw [recursiveSemaevAt_eval, recursiveSemaevAffine_eval]
  congr 1
  funext i
  induction i using Fin.lastCases <;> simp

theorem recursiveSemaevSlice_eval (n : ℕ) (W : WeierstrassCurve A)
    (z : Fin (n+1) → A×A) (x : A) :
    (recursiveSemaevSlice n W z).eval x = recursiveSemaev n W (Fin.snoc z (x,1)) := by
  change (Polynomial.evalRingHom x) (recursiveSemaev n (W.map C) _) = _
  rw [recursiveSemaev_map]
  congr 1
  · ext <;> simp
  · funext i
    induction i using Fin.lastCases <;> simp [mapSemaevPair]

theorem bivariateCoeffSwap (g : A[X][X]) (i j : ℕ) :
    ((Polynomial.Bivariate.swap g).coeff i).coeff j = (g.coeff j).coeff i := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial a p =>
    induction p using Polynomial.induction_on' with
    | add f g hf hg => simp [map_add, hf, hg]
    | monomial b c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      by_cases hi : i = b <;> by_cases hj : j = a
      · subst i j
        simp only [coeff_monomial_same]
      · subst i
        rw [coeff_monomial_same, coeff_monomial_of_ne _ hj,
          coeff_monomial_of_ne _ hj, coeff_zero]
      · subst j
        rw [coeff_monomial_of_ne _ hi, coeff_zero, coeff_monomial_same,
          coeff_monomial_of_ne _ hi]
      · rw [coeff_monomial_of_ne _ hi, coeff_monomial_of_ne _ hj, coeff_zero, coeff_zero]

private theorem ternaryBivariateSwap (W : WeierstrassCurve A) (p : A×A) :
    let g := ternarySemaevPolynomial (W.map C) (mapSemaevPair C p) (X,1)
    Polynomial.Bivariate.swap g = g := by
  dsimp only
  rw [← ternarySemaevValue_indeterminate]
  let W' := (W.map (C : A →+* A[X])).map (C : A[X] →+* A[X][X])
  let S : A[X][X] ≃ₐ[A] A[X][X] := Polynomial.Bivariate.swap
  let p' : A[X][X]×A[X][X] := (C (C p.1), C (C p.2))
  change S.toRingHom (ternarySemaevValue W' p' (C X,1) (X,1)) =
    ternarySemaevValue W' p' (C X,1) (X,1)
  rw [ternarySemaevValue_map]
  have curve : W'.map S.toRingHom = W' := by
    ext <;> simp [W', S, Polynomial.Bivariate.swap_C_C]
  rw [curve]
  have point : mapSemaevPair S.toRingHom p' = p' := by
    simp [p', S, mapSemaevPair, Polynomial.Bivariate.swap_C_C]
  rw [point]
  change ternarySemaevValue W' p'
    (S (C X), S 1) (S X, S 1) = _
  rw [map_one, Polynomial.Bivariate.swap_X, Polynomial.Bivariate.swap_Y]
  exact ternarySemaevValue_swap_last W' p' _ _

theorem ternaryPolynomialAtInfinity (W : WeierstrassCurve A) (p : A×A) :
    ternarySemaevPolynomial W p (1,0) = (C p.1-C p.2*X)^2 := by
  simp [ternarySemaevPolynomial, ternaryLeading, ternaryLinear, ternaryConstant, map_ofNat]
  ring

theorem ternaryBivariateCoefficientLedger (W : WeierstrassCurve A) (p : A×A) :
    let g := ternarySemaevPolynomial (W.map C) (mapSemaevPair C p) (X,1)
    (∀ i, (g.coeff i).natDegree ≤ 2) ∧
      (∀ i, (g.coeff i).coeff 2 = (ternarySemaevPolynomial W p (1,0)).coeff i) := by
  dsimp only
  let g := ternarySemaevPolynomial (W.map C) (mapSemaevPair C p) (X,1)
  have symm : Polynomial.Bivariate.swap g = g := ternaryBivariateSwap W p
  have degree : g.natDegree ≤ 2 := ternarySemaevPolynomial_degree _ _ _
  have swap (i j : ℕ) : (g.coeff i).coeff j = (g.coeff j).coeff i := by
    simpa only [symm] using bivariateCoeffSwap g i j
  refine ⟨fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [swap, coeff_eq_zero_of_natDegree_lt (degree.trans_lt hj), coeff_zero]
  · change (g.coeff i).coeff 2 = _
    rw [swap, ternaryPolynomialAtInfinity]
    change ((ternarySemaevPolynomial (W.map C) (mapSemaevPair C p) (X,1)).coeff 2).coeff i = _
    rw [ternarySemaevPolynomial_coeff_two]
    simp [ternaryLeading, mapSemaevPair]

theorem recursiveSemaevSlice_zero (W : WeierstrassCurve A) (z : Fin 1 → A×A) :
    recursiveSemaevSlice 0 W z = C (z 0).1 - C (z 0).2*X := by
  simp [recursiveSemaevSlice, recursiveSemaev, mapSemaevPair, Fin.snoc]

theorem recursiveSemaevSlice_one (W : WeierstrassCurve A) (z : Fin 2 → A×A) :
    recursiveSemaevSlice 1 W z = ternarySemaevPolynomial W (z 0) (z 1) := by
  simp [recursiveSemaevSlice, recursiveSemaev, Fin.snoc, ternarySemaevValue_indeterminate]

private theorem secondLastIndex (n : ℕ) :
    Fin.natAdd (n+2) (0 : Fin 2) = (Fin.last (n+2)).castSucc := by
  apply Fin.ext
  simp

private theorem lastIndex (n : ℕ) :
    Fin.natAdd (n+2) (1 : Fin 2) = Fin.last (n+3) := by
  apply Fin.ext
  simp

private theorem prefixIndex (n : ℕ) (i : Fin (n+2)) :
    Fin.castAdd 2 i = (Fin.castAdd 1 i).castSucc := rfl

theorem recursiveSemaevSlice_step (n : ℕ) (W : WeierstrassCurve A)
    (z : Fin (n+3) → A×A) :
    recursiveSemaevSlice (n+2) W z =
      ((recursiveSemaevSlice (n+1) W (fun i => z (Fin.castAdd 1 i))).map C).resultant
        (ternarySemaevPolynomial (W.map C) (mapSemaevPair C (z (Fin.last (n+2)))) (X,1))
        (2^(n+1)) 2 := by
  unfold recursiveSemaevSlice at *
  rw [recursiveSemaev_step]
  rw [secondLastIndex, lastIndex, Fin.snoc_castSucc, Fin.snoc_last]
  congr 1
  change recursiveSemaevSlice (n+1) (W.map C)
    (fun i => Fin.snoc (α := fun _ => A[X]×A[X])
      (fun j => mapSemaevPair C (z j)) (X,1) (Fin.castAdd 2 i)) =
      (recursiveSemaevSlice (n+1) W (fun i => z (Fin.castAdd 1 i))).map C
  rw [recursiveSemaevSlice_map]
  congr 1
  funext i
  rw [prefixIndex, Fin.snoc_castSucc]

/-- The last affine slice retains its prescribed degree on homogenization.
Extracting that coefficient gives evaluation at infinity, even when
specialized tuples make that coefficient vanish. -/
theorem recursiveSemaevSlice_degree_and_infinity (n : ℕ) (W : WeierstrassCurve A)
    (z : Fin (n+1) → A×A) :
    (recursiveSemaevSlice n W z).natDegree ≤ 2^n ∧
      (recursiveSemaevSlice n W z).coeff (2^n) =
        recursiveSemaev n W (Fin.snoc z (1,0)) := by
  cases n with
  | zero =>
    rw [recursiveSemaevSlice_zero]
    constructor
    · refine (natDegree_sub_le_of_le (m := 0) (n := 1) ?_ ?_).trans (by decide)
      · simp
      · simpa only [pow_one] using natDegree_C_mul_X_pow_le (R := A) (z 0).2 1
    · simp [recursiveSemaev, Fin.snoc, Polynomial.coeff_C]
  | succ n =>
    cases n with
    | zero =>
      rw [recursiveSemaevSlice_one]
      refine ⟨ternarySemaevPolynomial_degree _ _ _,?_⟩
      simp [recursiveSemaev, Fin.snoc, ternarySemaevValue]
    | succ n =>
      rw [recursiveSemaevSlice_step]
      let f := recursiveSemaevSlice (n+1) W (fun i => z (Fin.castAdd 1 i))
      let p := z (Fin.last (n+2))
      let g := ternarySemaevPolynomial (W.map C) (mapSemaevPair C p) (X,1)
      let gTop := ternarySemaevPolynomial W p (1,0)
      have fBound (i : ℕ) : (((f.map C).coeff i) : A[X]).natDegree ≤ 0 := by simp
      have fTop (i : ℕ) : f.coeff i = ((f.map C).coeff i).coeff 0 := by simp
      have h := resultantTopOfCoefficientBounds (f.map C) g f gTop
        (2^(n+1)) 2 0 2 fBound (ternaryBivariateCoefficientLedger W p).1 fTop
        (fun i => ((ternaryBivariateCoefficientLedger W p).2 i).symm)
      simp only [mul_zero, add_zero, ← pow_succ] at h
      refine ⟨h.1,h.2.trans ?_⟩
      rw [recursiveSemaev_step (A := A)]
      rw [secondLastIndex, lastIndex, Fin.snoc_castSucc, Fin.snoc_last]
      congr 2
      change recursiveSemaevSlice (n+1) W (fun i => z (Fin.castAdd 1 i)) =
        recursiveSemaevSlice (n+1) W (fun i => Fin.snoc (α := fun _ => A×A)
          z (1,0) (Fin.castAdd 2 i))
      congr 1
      funext i
      rw [prefixIndex, Fin.snoc_castSucc]

end PolynomialLaw

section SignedZeros

variable {K : Type u} [Field K]

/-- Use the standard homogeneous representative of an affine value or
of infinity. -/
def semaevProjectivePair : Option K → K×K
  | none => (1,0)
  | some x => (x,1)

theorem recursiveSemaevSlice_root (n : ℕ) (W : WeierstrassCurve K)
    (z : Fin (n+1) → K×K) (x : Option K) :
    projectiveRoot (recursiveSemaevSlice n W z) (2^n) x ↔
      recursiveSemaev n W (Fin.snoc z (semaevProjectivePair x)) = 0 := by
  cases x with
  | none =>
    change (recursiveSemaevSlice n W z).coeff (2^n) = 0 ↔ _
    rw [(recursiveSemaevSlice_degree_and_infinity n W z).2]
    rfl
  | some x =>
    change (recursiveSemaevSlice n W z).eval x = 0 ↔ _
    rw [recursiveSemaevSlice_eval]
    rfl

variable {W : WeierstrassCurve.Affine K}

theorem semaevProjectivePair_abscissa (P : W.Point) :
    semaevProjectivePair (pointAbscissa P) = (P.xRep 0,P.xRep 1) := by
  cases P <;> simp [semaevProjectivePair, pointAbscissa, Affine.Point.xRep]

theorem ternarySemaevPolynomial_abscissas (P Q : W.Point) :
    ternarySemaevPolynomial W (semaevProjectivePair (pointAbscissa P))
      (semaevProjectivePair (pointAbscissa Q)) = ternarySlice P Q := by
  rw [semaevProjectivePair_abscissa, semaevProjectivePair_abscissa]
  unfold ternarySlice
  simp [ternarySemaevPolynomial, ternaryLeading, ternaryLinear, ternaryConstant,
    WeierstrassCurve.addSubMap, Affine.Point.sym2x_eq, map_ofNat]
  ring

theorem pointAbscissaSurjective [IsAlgClosed K] [W.IsElliptic] :
    Function.Surjective (pointAbscissa (W := W)) := by
  intro z
  cases z with
  | none => exact ⟨0,rfl⟩
  | some x =>
    let f : K[X] := X^2+C (W.a₁*x+W.a₃)*X-C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
    have top : f.coeff 2 = 1 := by
      simp only [f, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
      simp
    have degree : 2 ≤ f.natDegree := le_natDegree_of_ne_zero (by rw [top]; exact one_ne_zero)
    have nonconstant : f.degree ≠ 0 := by
      intro degreeZero
      have h : f.natDegree = 0 := natDegree_eq_of_degree_eq_some (p := f) (n := 0) degreeZero
      omega
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root f nonconstant
    have affine : W.Equation x y := by
      rw [Affine.equation_iff]
      have hy' : y^2+(W.a₁*x+W.a₃)*y = x^3+W.a₂*x^2+W.a₄*x+W.a₆ := by
        simpa [Polynomial.IsRoot.def, f, sub_eq_zero] using hy
      convert hy' using 1
      ring
    exact ⟨Affine.Point.mk affine, rfl⟩

private theorem mapProjectivePairSnoc {r : ℕ} (z : Fin r → Option K) (x : Option K) :
    (fun i => semaevProjectivePair
      (Fin.snoc (α := fun _ => Option K) z x i)) =
      Fin.snoc (α := fun _ => K×K) (fun i => semaevProjectivePair (z i)) (semaevProjectivePair x) := by
  funext i
  induction i using Fin.lastCases <;> simp

variable [DecidableEq K] [IsAlgClosed K] [W.IsElliptic]

theorem ternarySemaevPolynomial_root_iff (z : Fin 2 → Option K) (x : Option K) :
    projectiveRoot (ternarySemaevPolynomial W (semaevProjectivePair (z 0))
      (semaevProjectivePair (z 1))) 2 x ↔
      signedSumZero (W := W) (Fin.snoc z x) := by
  obtain ⟨P,p⟩ := pointAbscissaSurjective (W := W) (z 0)
  obtain ⟨Q,q⟩ := pointAbscissaSurjective (W := W) (z 1)
  obtain ⟨R,r⟩ := pointAbscissaSurjective (W := W) x
  have zEq : ![pointAbscissa P,pointAbscissa Q] = z := by
    funext i
    fin_cases i
    · exact p
    · exact q
  rw [← p, ← q, ← r, ternarySemaevPolynomial_abscissas, ternaryRootIffSignedSum]
  rw [zEq]

private theorem snocPrefix {r : ℕ} {B : Type*} (z : Fin (r+1) → B) :
    Fin.snoc (α := fun _ => B) (fun i => z i.castSucc) (z (Fin.last r)) = z := by
  funext i
  induction i using Fin.lastCases <;> simp

omit [DecidableEq K] [IsAlgClosed K] in
private theorem projectivePairBracketZero (x y : Option K) :
    (semaevProjectivePair x).1*(semaevProjectivePair y).2 -
        (semaevProjectivePair x).2*(semaevProjectivePair y).1 = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [semaevProjectivePair, sub_eq_zero]

/-- For every arity, the particular normalized fixed-degree resultant
polynomial vanishes exactly on tuples with zero-sum elliptic lifts.
The option-valued abscissas include infinity and may repeat. -/
theorem recursiveSemaevZeroIffSignedSum (n : ℕ) (z : Fin (n+2) → Option K) :
    recursiveSemaev n W (fun i => semaevProjectivePair (z i)) = 0 ↔
      signedSumZero (W := W) z := by
  induction n with
  | zero =>
    rw [recursiveSemaev, projectivePairBracketZero]
    let headTuple : Fin 1 → Option K := fun _ => z 0
    have shape : Fin.snoc (α := fun _ => Option K) headTuple (z 1) = z := by
      funext i
      fin_cases i <;> rfl
    conv_rhs => rw [← shape, signedSumZeroSnoc]
    simp only [Fin.sum_univ_one, pointAbscissaNeg, headTuple]
    constructor
    · intro h
      obtain ⟨P, p⟩ := pointAbscissaSurjective (W := W) (z 0)
      refine ⟨fun _ => P, fun _ => p, ?_⟩
      exact p.trans h
    · rintro ⟨P, lift, last⟩
      exact (lift 0).symm.trans last
  | succ n ih =>
    cases n with
    | zero =>
      let headTuple : Fin 2 → Option K := fun i => z i.castSucc
      let x := z (Fin.last 2)
      have optionShape : Fin.snoc (α := fun _ => Option K) headTuple x = z := snocPrefix z
      have pairShape := mapProjectivePairSnoc headTuple x
      rw [optionShape] at pairShape
      rw [pairShape, ← recursiveSemaevSlice_root, recursiveSemaevSlice_one]
      exact (ternarySemaevPolynomial_root_iff headTuple x).trans (by rw [optionShape])
    | succ n =>
      let headTuple : Fin (n+2) → Option K := fun i => z (Fin.castAdd 2 i)
      let tail : Fin 2 → Option K := fun i => z (Fin.natAdd (n+2) i)
      let f := recursiveSemaevSlice (n+1) W (fun i => semaevProjectivePair (headTuple i))
      let g := ternarySemaevPolynomial W (semaevProjectivePair (tail 0))
        (semaevProjectivePair (tail 1))
      have shape : Fin.append headTuple tail = z := by
        funext i
        induction i using Fin.addCases <;> simp [headTuple, tail]
      have first (x : Option K) : projectiveRoot f (2^(n+1)) x ↔
          signedSumZero (W := W) (Fin.snoc headTuple x) := by
        rw [recursiveSemaevSlice_root, ← mapProjectivePairSnoc]
        exact ih _
      have second (x : Option K) : projectiveRoot g 2 x ↔
          signedSumZero (W := W) (Fin.snoc tail x) := ternarySemaevPolynomial_root_iff tail x
      rw [recursiveSemaev_step]
      have h := resultantZeroIffSignedSumAppend headTuple tail f g (by positivity) (by decide)
        (recursiveSemaevSlice_degree_and_infinity _ _ _).1
        (ternarySemaevPolynomial_degree _ _ _) first second
      rw [shape] at h
      exact h

/-- The concrete finite source polynomial has the signed-lift zero set. -/
theorem recursiveSemaevAffineZeroIffSignedSum (n : ℕ) (x : Fin (n+2) → K) :
    MvPolynomial.eval x (recursiveSemaevAffine n W) = 0 ↔
      signedSumZero (W := W) (fun i => some (x i)) := by
  rw [recursiveSemaevAffine_eval]
  exact recursiveSemaevZeroIffSignedSum n (fun i => some (x i))

/-- The concrete finite polynomial over a base field has the same zero
test after extension to an algebraically closed field. -/
theorem recursiveSemaevAffineEval₂ZeroIffSignedSum {A : Type u} [CommRing A]
    (n : ℕ) (φ : A →+* K) (W₀ : WeierstrassCurve A) [(W₀.map φ).IsElliptic]
    (x : Fin (n+2) → K) :
    (recursiveSemaevAffine n W₀).eval₂ φ x = 0 ↔
      signedSumZero (W := W₀.map φ) (fun i => some (x i)) := by
  rw [MvPolynomial.eval₂_eq_eval_map, recursiveSemaevAffine_map]
  exact recursiveSemaevAffineZeroIffSignedSum n x

end SignedZeros

end SemaevLastFall
