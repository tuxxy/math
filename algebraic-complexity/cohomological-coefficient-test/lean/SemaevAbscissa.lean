module

public import SemaevGeometry
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The two affine charts of the abscissa cover

Both charts are quadratic algebras over the affine charts of the target.
On their overlap the coordinates are related by `s = x⁻¹` and `v = s²y`.
-/

public section

namespace SemaevGeometry.Abscissa

open Polynomial AlgebraicGeometry CategoryTheory

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

noncomputable def finiteEquation (a b : R) : R[X] := X^3 + C a * X + C b

noncomputable def infinityEquation (a b : R) : R[X] := X + C a * X^3 + C b * X^4

@[simp] theorem finiteEquation_eval₂ (a b : R) (f : R →+* S) (x : S) :
    (finiteEquation a b).eval₂ f x = x^3 + f a * x + f b := by
  simp [finiteEquation]

@[simp] theorem infinityEquation_eval₂ (a b : R) (f : R →+* S) (x : S) :
    (infinityEquation a b).eval₂ f x = x + f a * x^3 + f b * x^4 := by
  simp [infinityEquation]

theorem shortWeierstrassPolynomial (W : WeierstrassCurve.Affine R)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) :
    W.polynomial = X^2 - C (finiteEquation W.a₄ W.a₆) := by
  simp [WeierstrassCurve.Affine.polynomial, finiteEquation, short₁, short₂, short₃]

/-- The abscissa of the quadratic chart. -/
noncomputable def axis (rhs : R[X]) : AbscissaChart rhs := AdjoinRoot.of (X^2 - C rhs) X

theorem axis_eq_algebraMap (rhs : R[X]) :
    axis rhs = algebraMap R[X] (AbscissaChart rhs) X := by
  rw [axis, AdjoinRoot.algebraMap_eq]

/-- The square-root coordinate of the quadratic chart. -/
noncomputable def ordinate (rhs : R[X]) : AbscissaChart rhs := AdjoinRoot.root (X^2 - C rhs)

/-- A chart map from the assigned abscissa and square-root coordinates. -/
noncomputable def chartHom (rhs : R[X]) (base : R →+* S) (x y : S)
    (onEquation : y^2 = rhs.eval₂ base x) : AbscissaChart rhs →+* S :=
  AdjoinRoot.lift (eval₂RingHom base x) y (by
    simp [onEquation])

@[simp] theorem chartHom_axis (rhs : R[X]) (base : R →+* S) (x y : S)
    (onEquation : y^2 = rhs.eval₂ base x) : chartHom rhs base x y onEquation (axis rhs) = x := by
  simp [chartHom, axis]

@[simp] theorem chartHom_ordinate (rhs : R[X]) (base : R →+* S) (x y : S)
    (onEquation : y^2 = rhs.eval₂ base x) : chartHom rhs base x y onEquation (ordinate rhs) = y := by
  simp [chartHom, ordinate]

theorem ordinate_square (rhs : R[X]) : ordinate rhs ^ 2 = AdjoinRoot.of (X^2 - C rhs) rhs := by
  have h := AdjoinRoot.eval₂_root (X^2 - C rhs)
  simpa [ordinate, sub_eq_zero] using h

noncomputable def infinityFactor (a b : R) : R[X] := 1 + C a * X^2 + C b * X^3

/-- In the quadratic chart at infinity, the pullback of the ideal of infinity
is the square of the ordinate ideal wherever the factor that is `1` at the
origin is invertible. -/
theorem infinity_axisIdeal_eq_square (a b : R)
    (f : AbscissaChart (infinityEquation a b) →+* S)
    (hu : IsUnit (f (AdjoinRoot.of (X^2 - C (infinityEquation a b)) (infinityFactor a b)))) :
    Ideal.span {f (axis (infinityEquation a b))} =
      Ideal.span {f (ordinate (infinityEquation a b))} ^ 2 := by
  have eq : infinityEquation a b = X * infinityFactor a b := by
    unfold infinityEquation infinityFactor
    ring
  let u := f (AdjoinRoot.of (X^2 - C (infinityEquation a b)) (infinityFactor a b))
  have h : f (ordinate (infinityEquation a b)) ^ 2 = f (axis (infinityEquation a b)) * u := by
    rw [← map_pow, ordinate_square]
    let e := f.comp (AdjoinRoot.of (X^2 - C (infinityEquation a b)))
    change e (infinityEquation a b) = e X * e (infinityFactor a b)
    exact (congrArg e eq).trans (map_mul e _ _)
  rw [Ideal.span_singleton_pow, h]
  refine le_antisymm (Ideal.span_singleton_le_span_singleton.mpr ?_) (Ideal.span_singleton_le_span_singleton.mpr ⟨u, rfl⟩)
  rcases hu with ⟨v, hv⟩
  have hvu : (v : S) = u := hv
  refine ⟨↑v⁻¹, ?_⟩
  change f (axis (infinityEquation a b)) = (f (axis (infinityEquation a b)) * u) * ↑v⁻¹
  rw [mul_assoc, ← hvu, Units.mul_inv, mul_one]

/-- Constants in an abscissa chart. -/
noncomputable def chartConstants (rhs : R[X]) : R →+* AbscissaChart rhs :=
  (AdjoinRoot.of (X^2 - C rhs)).comp C

theorem chartConstants_eq_algebraMap (rhs : R[X]) :
    chartConstants rhs = algebraMap R (AbscissaChart rhs) := by
  rw [chartConstants, AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]

theorem chartHom_ext {rhs : R[X]} {f g : AbscissaChart rhs →+* S}
    (constants : ∀ c, f (chartConstants rhs c) = g (chartConstants rhs c))
    (axis_eq : f (axis rhs) = g (axis rhs))
    (ordinate_eq : f (ordinate rhs) = g (ordinate rhs)) : f = g := by
  apply AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext constants axis_eq) ordinate_eq

theorem ordinate_square_finite (a b : R) :
    ordinate (finiteEquation a b)^2 = axis (finiteEquation a b)^3 +
      chartConstants (finiteEquation a b) a * axis (finiteEquation a b) +
      chartConstants (finiteEquation a b) b := by
  rw [ordinate_square]
  let f := AdjoinRoot.of (X^2 - C (finiteEquation a b))
  change f (X^3 + C a * X + C b) = f X ^ 3 + f (C a) * f X + f (C b)
  simp only [map_add, map_pow, map_mul]

theorem ordinate_square_infinity (a b : R) :
    ordinate (infinityEquation a b)^2 = axis (infinityEquation a b) +
      chartConstants (infinityEquation a b) a * axis (infinityEquation a b)^3 +
      chartConstants (infinityEquation a b) b * axis (infinityEquation a b)^4 := by
  rw [ordinate_square]
  let f := AdjoinRoot.of (X^2 - C (infinityEquation a b))
  change f (X + C a * X^3 + C b * X^4) = f X + f (C a) * f X ^ 3 + f (C b) * f X ^ 4
  simp only [map_add, map_pow, map_mul]

@[simp] theorem chartHom_constant (rhs : R[X]) (base : R →+* S) (x y : S)
    (onEquation : y^2 = rhs.eval₂ base x) (c : R) :
    chartHom rhs base x y onEquation (chartConstants rhs c) = base c := by
  simp [chartHom, chartConstants]

abbrev ReciprocalOpen (rhs : R[X]) := Localization.Away (axis rhs)

/-- The abscissa becomes a unit on the overlap. -/
noncomputable def axisUnit (rhs : R[X]) : (ReciprocalOpen rhs)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := ReciprocalOpen rhs) (axis rhs)).unit

theorem axisUnit_value (rhs : R[X]) : (axisUnit rhs : ReciprocalOpen rhs) =
    algebraMap (AbscissaChart rhs) (ReciprocalOpen rhs) (axis rhs) :=
  (IsLocalization.Away.algebraMap_isUnit (S := ReciprocalOpen rhs) (axis rhs)).unit_spec

theorem reciprocal_cubic_of_quartic (a b v : S) (s : Sˣ)
    (hv : v^2 = (s : S) + a*(s : S)^3 + b*(s : S)^4) :
    (((↑(s⁻¹) : S)^2)*v)^2 = (↑(s⁻¹) : S)^3 + a*(↑(s⁻¹) : S) + b := by
  let x : S := ↑(s⁻¹)
  have inverse : x * (s : S) = 1 := by simp [x]
  change (x^2*v)^2 = x^3+a*x+b
  calc
    _ = x^4*v^2 := by ring
    _ = x^3*(x*(s : S)) + a*x*(x*(s : S))^3 + b*(x*(s : S))^4 := by rw [hv]; ring
    _ = _ := by simp [inverse]

/-! The overlap substitutions are ring homomorphisms, also over
nonreduced coefficient rings. -/

noncomputable def infinityToFiniteOpen (a b : R) :
    AbscissaChart (infinityEquation a b) →+* ReciprocalOpen (finiteEquation a b) := by
  let rhs := finiteEquation a b
  let j := algebraMap (AbscissaChart rhs) (ReciprocalOpen rhs)
  let base := j.comp (chartConstants rhs)
  let u := axisUnit rhs
  let y := j (ordinate rhs)
  refine chartHom (infinityEquation a b) base ↑(u⁻¹) ((↑(u⁻¹) : ReciprocalOpen rhs)^2*y) ?_
  have rel : y^2 = (u : ReciprocalOpen rhs)^3 + base a * (u : ReciprocalOpen rhs) + base b := by
    rw [axisUnit_value]
    change (j (ordinate rhs))^2 = j (axis rhs)^3 + j (chartConstants rhs a)*j (axis rhs) +
      j (chartConstants rhs b)
    rw [← map_pow, ordinate_square]
    change j ((AdjoinRoot.of (X^2 - C rhs)) (X^3 + C a * X + C b)) = _
    simp only [axis, chartConstants, map_add, map_pow, map_mul, RingHom.comp_apply]
  simpa [infinityEquation] using abscissa_reciprocal_chart (base a) (base b) y u rel

noncomputable def finiteToInfinityOpen (a b : R) :
    AbscissaChart (finiteEquation a b) →+* ReciprocalOpen (infinityEquation a b) := by
  let rhs := infinityEquation a b
  let j := algebraMap (AbscissaChart rhs) (ReciprocalOpen rhs)
  let base := j.comp (chartConstants rhs)
  let u := axisUnit rhs
  let y := j (ordinate rhs)
  refine chartHom (finiteEquation a b) base ↑(u⁻¹) ((↑(u⁻¹) : ReciprocalOpen rhs)^2*y) ?_
  have rel : y^2 = (u : ReciprocalOpen rhs) + base a * (u : ReciprocalOpen rhs)^3 +
      base b * (u : ReciprocalOpen rhs)^4 := by
    rw [axisUnit_value]
    change (j (ordinate rhs))^2 = j (axis rhs) + j (chartConstants rhs a)*j (axis rhs)^3 +
      j (chartConstants rhs b)*j (axis rhs)^4
    rw [← map_pow, ordinate_square]
    change j ((AdjoinRoot.of (X^2 - C rhs)) (X + C a * X^3 + C b * X^4)) = _
    simp only [axis, chartConstants, map_add, map_pow, map_mul, RingHom.comp_apply]
  simpa [finiteEquation] using reciprocal_cubic_of_quartic (base a) (base b) y u rel

@[simp] theorem infinityToFiniteOpen_axis (a b : R) :
    infinityToFiniteOpen a b (axis (infinityEquation a b)) =
      (↑((axisUnit (finiteEquation a b))⁻¹) : ReciprocalOpen (finiteEquation a b)) := by
  simp [infinityToFiniteOpen]

@[simp] theorem infinityToFiniteOpen_ordinate (a b : R) :
    infinityToFiniteOpen a b (ordinate (infinityEquation a b)) =
      (↑((axisUnit (finiteEquation a b))⁻¹) : ReciprocalOpen (finiteEquation a b))^2 *
        algebraMap _ _ (ordinate (finiteEquation a b)) := by
  simp [infinityToFiniteOpen]

@[simp] theorem infinityToFiniteOpen_constant (a b c : R) :
    infinityToFiniteOpen a b (chartConstants (infinityEquation a b) c) =
      algebraMap _ _ (chartConstants (finiteEquation a b) c) := by
  simp [infinityToFiniteOpen]

section Overlap

variable {p q : R[X]}

private noncomputable def localMap (rhs : R[X]) : AbscissaChart rhs →+* ReciprocalOpen rhs :=
  algebraMap _ _

private noncomputable def liftReciprocal (f : AbscissaChart p →+* ReciprocalOpen q)
    (axisEq : f (axis p) = ↑((axisUnit q)⁻¹)) : ReciprocalOpen p →+* ReciprocalOpen q :=
  IsLocalization.Away.lift (axis p) (axisEq.symm ▸ ((axisUnit q)⁻¹).isUnit)

@[simp] private theorem liftReciprocal_localMap (f : AbscissaChart p →+* ReciprocalOpen q)
    (axisEq : f (axis p) = ↑((axisUnit q)⁻¹)) (x : AbscissaChart p) :
    liftReciprocal f axisEq (localMap p x) = f x :=
  IsLocalization.Away.lift_eq (axis p) _ _

private theorem liftReciprocal_inverseAxis (f : AbscissaChart p →+* ReciprocalOpen q)
    (axisEq : f (axis p) = ↑((axisUnit q)⁻¹)) :
    liftReciprocal f axisEq (↑((axisUnit p)⁻¹)) = ↑(axisUnit q) := by
  let unitMap := Units.map (liftReciprocal f axisEq).toMonoidHom
  have image : unitMap (axisUnit p) = (axisUnit q)⁻¹ := by
    apply Units.ext
    change liftReciprocal f axisEq ↑(axisUnit p) = ↑((axisUnit q)⁻¹)
    rw [axisUnit_value, ← show localMap p = algebraMap _ _ by rfl, liftReciprocal_localMap, axisEq]
  have inverse : unitMap ((axisUnit p)⁻¹) = axisUnit q := by rw [map_inv, image, inv_inv]
  exact congrArg (fun a : (ReciprocalOpen q)ˣ => (a : ReciprocalOpen q)) inverse

private theorem reciprocal_comp (f : AbscissaChart p →+* ReciprocalOpen q)
    (g : AbscissaChart q →+* ReciprocalOpen p)
    (fAxis : f (axis p) = ↑((axisUnit q)⁻¹)) (gAxis : g (axis q) = ↑((axisUnit p)⁻¹))
    (fOrd : f (ordinate p) = (↑((axisUnit q)⁻¹) : ReciprocalOpen q)^2 * localMap q (ordinate q))
    (gOrd : g (ordinate q) = (↑((axisUnit p)⁻¹) : ReciprocalOpen p)^2 * localMap p (ordinate p))
    (fConst : ∀ c, f (chartConstants p c) = localMap q (chartConstants q c))
    (gConst : ∀ c, g (chartConstants q c) = localMap p (chartConstants p c)) :
    (liftReciprocal g gAxis).comp (liftReciprocal f fAxis) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (axis p))
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change liftReciprocal g gAxis (liftReciprocal f fAxis (localMap p (chartConstants p c))) = _
      rw [liftReciprocal_localMap, fConst, liftReciprocal_localMap, gConst]
      rfl
    · change liftReciprocal g gAxis (liftReciprocal f fAxis (localMap p (axis p))) = localMap p (axis p)
      rw [liftReciprocal_localMap, fAxis, liftReciprocal_inverseAxis, axisUnit_value]
      rfl
  · change liftReciprocal g gAxis (liftReciprocal f fAxis (localMap p (ordinate p))) =
      localMap p (ordinate p)
    rw [liftReciprocal_localMap, fOrd, map_mul, map_pow, liftReciprocal_inverseAxis,
      liftReciprocal_localMap, gOrd, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

/-- The two localizations describe the same reciprocal overlap. -/
noncomputable def reciprocalOpenIso (a b : R) :
    ReciprocalOpen (finiteEquation a b) ≃+* ReciprocalOpen (infinityEquation a b) := by
  let p := finiteEquation a b
  let q := infinityEquation a b
  let f := finiteToInfinityOpen a b
  let g := infinityToFiniteOpen a b
  have fAxis : f (axis p) = ↑((axisUnit q)⁻¹) := by simp [f, finiteToInfinityOpen, p, q]
  have gAxis : g (axis q) = ↑((axisUnit p)⁻¹) := by simp [g, infinityToFiniteOpen, p, q]
  have fOrd : f (ordinate p) = (↑((axisUnit q)⁻¹) : ReciprocalOpen q)^2 * localMap q (ordinate q) :=
    by simp [f, finiteToInfinityOpen, p, q, localMap]
  have gOrd : g (ordinate q) = (↑((axisUnit p)⁻¹) : ReciprocalOpen p)^2 * localMap p (ordinate p) :=
    by simp [g, infinityToFiniteOpen, p, q, localMap]
  have fConst (c : R) : f (chartConstants p c) = localMap q (chartConstants q c) :=
    by simp [f, finiteToInfinityOpen, p, q, localMap]
  have gConst (c : R) : g (chartConstants q c) = localMap p (chartConstants p c) :=
    by simp [g, infinityToFiniteOpen, p, q, localMap]
  exact RingEquiv.ofRingHom (liftReciprocal f fAxis) (liftReciprocal g gAxis)
    (reciprocal_comp g f gAxis fAxis gOrd fOrd gConst fConst)
    (reciprocal_comp f g fAxis gAxis fOrd gOrd fConst gConst)

end Overlap

/-- The chart morphism to the affine line. -/
noncomputable def chartProjection (rhs : R[X]) :
    Spec (CommRingCat.of (AbscissaChart rhs)) ⟶ Spec (CommRingCat.of R[X]) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X^2 - C rhs)))

theorem chartProjection_eq_specMap (rhs : R[X]) : chartProjection rhs =
    Spec.map (CommRingCat.ofHom (algebraMap R[X] (AbscissaChart rhs))) := by
  rw [chartProjection, AdjoinRoot.algebraMap_eq]

theorem chartProjection_finite [Nontrivial R] (rhs : R[X]) : IsFinite (chartProjection rhs) := by
  rw [chartProjection, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr (Module.Finite.of_basis (abscissaBasis rhs))

theorem chartProjection_surjective [Nontrivial R] (rhs : R[X]) : Surjective (chartProjection rhs) := by
  have finite := chartProjection_finite rhs
  rw [chartProjection, IsFinite.SpecMap_iff] at finite
  rw [chartProjection]
  refine ⟨finite.to_isIntegral.comap_surjective ?_⟩
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C _ (by decide))
  rw [degree_X_pow_sub_C (by decide : 0 < 2)]
  decide

theorem chartProjection_flat [Nontrivial R] (rhs : R[X]) : Flat (chartProjection rhs) := by
  rw [chartProjection, Flat.SpecMap_iff]
  have : Module.Free R[X] (AbscissaChart rhs) := Module.Free.of_basis (abscissaBasis rhs)
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

section PlaneChart

/-- The dehomogenization at `Y` of the short plane cubic. The root is `X/Y`
and the polynomial variable in the coefficient ring is `Z/Y`. -/
@[expose] noncomputable def planeInfinityPolynomial (a b : R) : R[X][X] :=
  X^3 + C (C a * X^2) * X - C (X - C b * X^3)

abbrev PlaneInfinityChart (a b : R) := AdjoinRoot (planeInfinityPolynomial a b)

@[expose] noncomputable def planeX (a b : R) : PlaneInfinityChart a b := AdjoinRoot.root _
@[expose] noncomputable def planeZ (a b : R) : PlaneInfinityChart a b := AdjoinRoot.of _ X
@[expose] noncomputable def planeConstants (a b : R) : R →+* PlaneInfinityChart a b := (AdjoinRoot.of _).comp C

/-- The open unit `1 - a(X/Y)(Z/Y) - b(Z/Y)²` contains the plane origin. -/
@[expose] noncomputable def planeFactor (a b : R) : PlaneInfinityChart a b :=
  1 - planeConstants a b a * planeX a b * planeZ a b - planeConstants a b b * planeZ a b ^ 2

@[expose] noncomputable def quarticFactor (a b : R) : AbscissaChart (infinityEquation a b) :=
  AdjoinRoot.of _ (infinityFactor a b)

abbrev PlaneOriginOpen (a b : R) := Localization.Away (planeFactor a b)
abbrev QuarticOriginOpen (a b : R) := Localization.Away (quarticFactor a b)

/-- The distinguished unit in the localization away from an element. -/
noncomputable def localizationUnit {T : Type*} [CommRing T] (c : T) : (Localization.Away c)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c).unit

private theorem localizationUnit_val {T : Type*} [CommRing T] (c : T) :
    (localizationUnit c : Localization.Away c) = algebraMap T _ c :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c).unit_spec

private theorem plane_equation (a b : R) :
    planeZ a b = planeX a b ^ 3 + planeConstants a b a * planeX a b * planeZ a b ^ 2 +
      planeConstants a b b * planeZ a b ^ 3 := by
  let p := planeInfinityPolynomial a b
  let k := eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p)
  have h : k (X^3 + C (C a * X^2) * X - C (X - C b * X^3)) = 0 :=
    AdjoinRoot.eval₂_root p
  simp only [k, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    map_mul, map_pow, map_sub] at h
  change planeX a b ^ 3 + planeConstants a b a * planeZ a b ^ 2 * planeX a b -
    (planeZ a b - planeConstants a b b * planeZ a b ^ 3) = 0 at h
  linear_combination -h

private noncomputable def planePointHom (a b : R) (base : R →+* S) (x z : S)
    (h : z = x^3 + base a*x*z^2 + base b*z^3) : PlaneInfinityChart a b →+* S :=
  AdjoinRoot.lift (eval₂RingHom base z) x (by
    simp only [planeInfinityPolynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      coe_eval₂RingHom]
    linear_combination -h)

@[simp] private theorem planePointHom_X (a b : R) (base : R →+* S) (x z : S) (h) :
    planePointHom a b base x z h (planeX a b) = x := by
  simp [planePointHom, planeX]

@[simp] private theorem planePointHom_Z (a b : R) (base : R →+* S) (x z : S) (h) :
    planePointHom a b base x z h (planeZ a b) = z := by
  simp [planePointHom, planeZ]

@[simp] private theorem planePointHom_constant (a b : R) (base : R →+* S) (x z : S) (h) (c : R) :
    planePointHom a b base x z h (planeConstants a b c) = base c := by
  simp [planePointHom, planeConstants]

private theorem plane_at_origin (a b : R) :
    let j : PlaneInfinityChart a b →+* PlaneOriginOpen a b := algebraMap _ _
    let u := localizationUnit (planeFactor a b)
    let x := j (planeX a b)
    let z := j (planeZ a b)
    let A := j (planeConstants a b a)
    let B := j (planeConstants a b b)
    let U : PlaneOriginOpen a b := ↑u⁻¹
    let s := x^2*U
    let v := x*U
    1 + A*s^2 + B*s^3 = U ∧ v^2 = s+A*s^3+B*s^4 ∧
      v*(u : PlaneOriginOpen a b) = x ∧ v^3*(u : PlaneOriginOpen a b)^2 = z := by
  dsimp only
  refine planeInfinity_toAbscissa _ _ _ _ _ ?_ ?_
  · rw [localizationUnit_val]
    change (algebraMap (PlaneInfinityChart a b) (PlaneOriginOpen a b))
      (1 - planeConstants a b a * planeX a b * planeZ a b - planeConstants a b b * planeZ a b ^ 2) = _
    simp
  · exact congrArg (algebraMap (PlaneInfinityChart a b) (PlaneOriginOpen a b)) (plane_equation a b) |>.trans
      (by simp)

private theorem quarticFactor_eq (a b : R) : quarticFactor a b =
    1 + chartConstants (infinityEquation a b) a * axis (infinityEquation a b)^2 +
      chartConstants (infinityEquation a b) b * axis (infinityEquation a b)^3 := by
  simp [quarticFactor, infinityFactor, chartConstants, axis]

private theorem quartic_at_origin (a b : R) :
    let q := infinityEquation a b
    let j : AbscissaChart q →+* QuarticOriginOpen a b := algebraMap _ _
    let w := localizationUnit (quarticFactor a b)
    let s := j (axis q)
    let v := j (ordinate q)
    let A := j (chartConstants q a)
    let B := j (chartConstants q b)
    let W : QuarticOriginOpen a b := ↑w⁻¹
    let x := v*W
    let z := v^3*W^2
    1 - A*x*z - B*z^2 = W ∧ z = x^3+A*x*z^2+B*z^3 ∧
      x^2*(w : QuarticOriginOpen a b) = s ∧ x*(w : QuarticOriginOpen a b) = v := by
  dsimp only
  refine abscissaInfinity_toPlane _ _ _ _ _ ?_ ?_
  · rw [localizationUnit_val]
    let j := algebraMap (AbscissaChart (infinityEquation a b)) (QuarticOriginOpen a b)
    exact (congrArg j (quarticFactor_eq a b)).trans (by simp [j])
  · rw [← map_pow, ordinate_square]
    let j := (algebraMap (AbscissaChart (infinityEquation a b)) (QuarticOriginOpen a b)).comp
      (AdjoinRoot.of (X^2-C (infinityEquation a b)))
    change j (X + C a * X^3 + C b * X^4) = j X + j (C a) * (j X)^3 + j (C b) * (j X)^4
    simp only [map_add,map_mul,map_pow]

/-- The reciprocal chart formula maps the plane coordinates into the quartic
chart localized at the factor that is one at the origin. -/
private noncomputable def planeToQuartic (a b : R) :
    PlaneInfinityChart a b →+* QuarticOriginOpen a b :=
  let j : AbscissaChart (infinityEquation a b) →+* QuarticOriginOpen a b := algebraMap _ _
  let w := localizationUnit (quarticFactor a b)
  let v := j (ordinate (infinityEquation a b))
  planePointHom a b (j.comp (chartConstants _)) (v*↑w⁻¹) (v^3*(↑w⁻¹ : QuarticOriginOpen a b)^2)
    (quartic_at_origin a b).2.1

/-- The plane chart formula maps the quartic coordinates into the plane
chart localized at the factor that is one at the origin. -/
private noncomputable def quarticToPlane (a b : R) :
    AbscissaChart (infinityEquation a b) →+* PlaneOriginOpen a b :=
  let j : PlaneInfinityChart a b →+* PlaneOriginOpen a b := algebraMap _ _
  let u := localizationUnit (planeFactor a b)
  let x := j (planeX a b)
  chartHom (infinityEquation a b) (j.comp (planeConstants a b)) (x^2*↑u⁻¹) (x*↑u⁻¹)
    (by simpa [infinityEquation] using (plane_at_origin a b).2.1)

private theorem planeToQuartic_unit (a b : R) :
    planeToQuartic a b (planeFactor a b) = ↑(localizationUnit (quarticFactor a b))⁻¹ := by
  simpa [planeToQuartic, planeFactor] using (quartic_at_origin a b).1

private theorem quarticToPlane_unit (a b : R) :
    quarticToPlane a b (quarticFactor a b) = ↑(localizationUnit (planeFactor a b))⁻¹ := by
  rw [quarticFactor_eq]
  simpa [quarticToPlane] using (plane_at_origin a b).1

private noncomputable def localizedMap {T V : Type u} [CommRing T] [CommRing V]
    {c : T} {d : V} (f : T →+* Localization.Away d) (h : f c = ↑(localizationUnit d)⁻¹) :
    Localization.Away c →+* Localization.Away d :=
  IsLocalization.Away.lift c (h.symm ▸ ((localizationUnit d)⁻¹).isUnit)

private theorem localizedMap_onBase {T V : Type u} [CommRing T] [CommRing V]
    {c : T} {d : V} (f : T →+* Localization.Away d) (h : f c = ↑(localizationUnit d)⁻¹) (x : T) :
    localizedMap f h (algebraMap T _ x) = f x := IsLocalization.Away.lift_eq c _ x

private theorem localizedMap_onInv {T V : Type u} [CommRing T] [CommRing V]
    {c : T} {d : V} (f : T →+* Localization.Away d) (h : f c = ↑(localizationUnit d)⁻¹) :
    localizedMap f h (↑(localizationUnit c)⁻¹) = ↑(localizationUnit d) := by
  let g := Units.map (localizedMap f h).toMonoidHom
  have mapUnit : g (localizationUnit c) = (localizationUnit d)⁻¹ := by
    apply Units.ext
    change localizedMap f h (↑(localizationUnit c)) = ↑(localizationUnit d)⁻¹
    rw [localizationUnit_val, localizedMap_onBase, h]
  have inverse : g ((localizationUnit c)⁻¹) = localizationUnit d := by rw [map_inv, mapUnit, inv_inv]
  exact congrArg (fun x : (Localization.Away d)ˣ => (x : Localization.Away d)) inverse

/-- The plane origin chart and reciprocal abscissa chart agree on the
principal open neighborhoods of infinity. -/
noncomputable def planeOriginOpenEquiv (a b : R) : PlaneOriginOpen a b ≃+* QuarticOriginOpen a b := by
  let f := planeToQuartic a b
  let g := quarticToPlane a b
  let F := localizedMap f (planeToQuartic_unit a b)
  let G := localizedMap g (quarticToPlane_unit a b)
  have Fbase (x : PlaneInfinityChart a b) : F (algebraMap _ _ x) = f x := localizedMap_onBase _ _ _
  have Gbase (x : AbscissaChart (infinityEquation a b)) : G (algebraMap _ _ x) = g x :=
    localizedMap_onBase _ _ _
  have Fu : F (↑(localizationUnit (planeFactor a b))⁻¹) = ↑(localizationUnit (quarticFactor a b)) :=
    localizedMap_onInv _ _
  have Gw : G (↑(localizationUnit (quarticFactor a b))⁻¹) = ↑(localizationUnit (planeFactor a b)) :=
    localizedMap_onInv _ _
  refine RingEquiv.ofRingHom F G ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (quarticFactor a b))
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change F (G (algebraMap _ _ (chartConstants (infinityEquation a b) c))) =
          algebraMap _ _ (chartConstants (infinityEquation a b) c)
        rw [Gbase, show g (chartConstants (infinityEquation a b) c) =
          algebraMap _ _ (planeConstants a b c) by simp [g, quarticToPlane], Fbase]
        simp [f, planeToQuartic]
      · change F (G (algebraMap _ _ (axis (infinityEquation a b)))) = algebraMap _ _ (axis (infinityEquation a b))
        rw [Gbase, show g (axis (infinityEquation a b)) = (algebraMap _ _ (planeX a b))^2 *
          (↑(localizationUnit (planeFactor a b))⁻¹ : PlaneOriginOpen a b) by simp [g, quarticToPlane],
          map_mul, map_pow, Fbase, Fu]
        simpa [f, planeToQuartic] using (quartic_at_origin a b).2.2.1
    · change F (G (algebraMap _ _ (ordinate (infinityEquation a b)))) =
        algebraMap _ _ (ordinate (infinityEquation a b))
      rw [Gbase, show g (ordinate (infinityEquation a b)) = (algebraMap _ _ (planeX a b)) *
        (↑(localizationUnit (planeFactor a b))⁻¹ : PlaneOriginOpen a b) by simp [g, quarticToPlane],
        map_mul, Fbase, Fu]
      simp [f, planeToQuartic]
  · apply IsLocalization.ringHom_ext (Submonoid.powers (planeFactor a b))
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change G (F (algebraMap _ _ (planeConstants a b c))) = algebraMap _ _ (planeConstants a b c)
        rw [Fbase, show f (planeConstants a b c) =
          algebraMap _ _ (chartConstants (infinityEquation a b) c) by simp [f, planeToQuartic], Gbase]
        simp [g, quarticToPlane]
      · change G (F (algebraMap _ _ (planeZ a b))) = algebraMap _ _ (planeZ a b)
        rw [Fbase, show f (planeZ a b) = (algebraMap _ _ (ordinate (infinityEquation a b)))^3 *
          (↑(localizationUnit (quarticFactor a b))⁻¹ : QuarticOriginOpen a b)^2 by simp [f, planeToQuartic],
          map_mul, map_pow, map_pow, Gbase, Gw]
        simpa [g, quarticToPlane] using (plane_at_origin a b).2.2.2
    · change G (F (algebraMap _ _ (planeX a b))) = algebraMap _ _ (planeX a b)
      rw [Fbase, show f (planeX a b) = (algebraMap _ _ (ordinate (infinityEquation a b))) *
        (↑(localizationUnit (quarticFactor a b))⁻¹ : QuarticOriginOpen a b) by simp [f, planeToQuartic],
        map_mul, Gbase, Gw]
      simp [g, quarticToPlane]

@[simp] theorem planeOriginOpenEquiv_X (a b : R) :
    planeOriginOpenEquiv a b (algebraMap _ _ (planeX a b)) =
      (algebraMap _ _ (ordinate (infinityEquation a b))) *
        (↑(localizationUnit (quarticFactor a b))⁻¹ : QuarticOriginOpen a b) := by
  change localizedMap (planeToQuartic a b) (planeToQuartic_unit a b)
    (algebraMap _ _ (planeX a b)) = _
  rw [localizedMap_onBase]
  simp [planeToQuartic]

@[simp] theorem planeOriginOpenEquiv_Z (a b : R) :
    planeOriginOpenEquiv a b (algebraMap _ _ (planeZ a b)) =
      (algebraMap _ _ (ordinate (infinityEquation a b)))^3 *
        (↑(localizationUnit (quarticFactor a b))⁻¹ : QuarticOriginOpen a b)^2 := by
  change localizedMap (planeToQuartic a b) (planeToQuartic_unit a b)
    (algebraMap _ _ (planeZ a b)) = _
  rw [localizedMap_onBase]
  simp [planeToQuartic]

@[simp] theorem planeOriginOpenEquiv_constant (a b c : R) :
    planeOriginOpenEquiv a b (algebraMap _ _ (planeConstants a b c)) =
      algebraMap _ _ (chartConstants (infinityEquation a b) c) := by
  change localizedMap (planeToQuartic a b) (planeToQuartic_unit a b)
    (algebraMap _ _ (planeConstants a b c)) = _
  rw [localizedMap_onBase]
  simp [planeToQuartic]

/-- Exact overlap identities between the normalized plane homogeneous
coordinates and the reciprocal abscissa coordinates. -/
theorem planeOrigin_overlap_coordinates (a b : R) :
    let q := infinityEquation a b
    let j : AbscissaChart q →+* QuarticOriginOpen a b := algebraMap _ _
    let s := j (axis q)
    let v := j (ordinate q)
    let W : QuarticOriginOpen a b := ↑(localizationUnit (quarticFactor a b))⁻¹
    let x := v*W
    let z := v^3*W^2
    x*s = z ∧ v*z = s^2 := by
  dsimp only
  let q := infinityEquation a b
  let j : AbscissaChart q →+* QuarticOriginOpen a b := algebraMap _ _
  let v := j (ordinate q)
  let s := j (axis q)
  let w := localizationUnit (quarticFactor a b)
  let W : QuarticOriginOpen a b := ↑w⁻¹
  have hw : (w : QuarticOriginOpen a b) * W = 1 := Units.mul_inv w
  have hsq : v^2 = s*(w : QuarticOriginOpen a b) := by
    rw [localizationUnit_val]
    change (j (ordinate q))^2 = j (axis q) * j (quarticFactor a b)
    rw [← map_mul, ← map_pow, ordinate_square]
    apply congrArg j
    change (AdjoinRoot.of (X^2-C q)) q =
      (AdjoinRoot.of (X^2-C q)) X * (AdjoinRoot.of (X^2-C q)) (infinityFactor a b)
    rw [← map_mul]
    congr 1
    unfold q infinityEquation infinityFactor
    ring
  have hv : v^2*W = s := by rw [hsq, mul_assoc, hw, mul_one]
  change (v*W)*s = v^3*W^2 ∧ v*(v^3*W^2) = s^2
  constructor
  · calc
      (v*W)*s = (v*W)*(v^2*W) := congrArg (fun t => (v*W)*t) hv.symm
      _ = v^3*W^2 := by ring
  · calc
      v*(v^3*W^2) = (v^2*W)^2 := by ring
      _ = s^2 := by rw [hv]

end PlaneChart

section Gluing

open CategoryTheory.Limits

variable (R)

@[expose] noncomputable def lineOverlapFinite :
    Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ Spec (CommRingCat.of R[X]) :=
  Spec.map (CommRingCat.ofHom Polynomial.toLaurent)

@[expose] noncomputable def lineOverlapInfinity :
    Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ Spec (CommRingCat.of R[X]) :=
  Spec.map (LaurentPolynomial.invert (R := R)).toRingEquiv.toCommRingCatIso.hom ≫ lineOverlapFinite R

instance : IsOpenImmersion (lineOverlapFinite R) := by
  let e : Localization.Away (X : R[X]) ≃ₐ[R[X]] LaurentPolynomial R :=
    IsLocalization.algEquiv (Submonoid.powers (X : R[X])) _ _
  have commute : CommRingCat.ofHom Polynomial.toLaurent =
      CommRingCat.ofHom (algebraMap R[X] (Localization.Away (X : R[X]))) ≫
        e.toRingEquiv.toCommRingCatIso.hom := (CommRingCat.hom_ext (RingHom.ext e.commutes)).symm
  rw [lineOverlapFinite, commute, Spec.map_comp]
  infer_instance

instance : IsOpenImmersion (lineOverlapInfinity R) := by
  unfold lineOverlapInfinity
  infer_instance

/-- The standard two-chart presentation of the projective line. -/
noncomputable abbrev gluedLine := pushout (lineOverlapFinite R) (lineOverlapInfinity R)

variable {R}

noncomputable def curveOverlapFinite (a b : R) :
    Spec (CommRingCat.of (ReciprocalOpen (finiteEquation a b))) ⟶
      Spec (CommRingCat.of (AbscissaChart (finiteEquation a b))) :=
  Spec.map (CommRingCat.ofHom (localMap (finiteEquation a b)))

noncomputable def curveOverlapInfinity (a b : R) :
    Spec (CommRingCat.of (ReciprocalOpen (finiteEquation a b))) ⟶
      Spec (CommRingCat.of (AbscissaChart (infinityEquation a b))) :=
  Spec.map (reciprocalOpenIso a b).symm.toCommRingCatIso.hom ≫
    Spec.map (CommRingCat.ofHom (localMap (infinityEquation a b)))

theorem curveOverlapFinite_eq_specMap (a b : R) :
    curveOverlapFinite a b = Spec.map (CommRingCat.ofHom
      (algebraMap (AbscissaChart (finiteEquation a b)) (ReciprocalOpen (finiteEquation a b)))) := by
  rfl

@[simp] theorem reciprocalOpenIso_symm_algebraMap (a b : R)
    (x : AbscissaChart (infinityEquation a b)) :
    (reciprocalOpenIso a b).symm (algebraMap _ _ x) = infinityToFiniteOpen a b x := by
  have hAxis : infinityToFiniteOpen a b (axis (infinityEquation a b)) =
      ↑((axisUnit (finiteEquation a b))⁻¹) := by simp [infinityToFiniteOpen]
  exact liftReciprocal_localMap (infinityToFiniteOpen a b) hAxis x

theorem curveOverlapInfinity_eq_specMap (a b : R) :
    curveOverlapInfinity a b = Spec.map (CommRingCat.ofHom (infinityToFiniteOpen a b)) := by
  rw [curveOverlapInfinity, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => reciprocalOpenIso_symm_algebraMap a b x

private theorem localMap_open (rhs : R[X]) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (localMap rhs))) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap
    (AbscissaChart rhs) (ReciprocalOpen rhs))))
  infer_instance

instance (a b : R) : IsOpenImmersion (curveOverlapFinite a b) :=
  localMap_open (finiteEquation a b)

instance (a b : R) : IsOpenImmersion (curveOverlapInfinity a b) := by
  unfold curveOverlapInfinity
  have := localMap_open (infinityEquation a b)
  exact IsOpenImmersion.comp _ _

/-- The double-cover model glued along the reciprocal overlap. -/
noncomputable abbrev gluedCurve (a b : R) := pushout (curveOverlapFinite a b) (curveOverlapInfinity a b)

private noncomputable def overlapEval (a b : R) :
    LaurentPolynomial R →+* ReciprocalOpen (finiteEquation a b) :=
  LaurentPolynomial.eval₂ ((localMap (finiteEquation a b)).comp (chartConstants (finiteEquation a b)))
    (axisUnit (finiteEquation a b))

private noncomputable def overlapProjection (a b : R) :
    Spec (CommRingCat.of (ReciprocalOpen (finiteEquation a b))) ⟶
      Spec (CommRingCat.of (LaurentPolynomial R)) :=
  Spec.map (CommRingCat.ofHom (overlapEval a b))

private theorem overlapProjection_finite (a b : R) :
    overlapProjection a b ≫ lineOverlapFinite R =
      curveOverlapFinite a b ≫ chartProjection (finiteEquation a b) := by
  unfold overlapProjection lineOverlapFinite curveOverlapFinite chartProjection
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change overlapEval a b (Polynomial.toLaurent (C c)) = _
    simp [overlapEval, chartConstants]
  · change overlapEval a b (Polynomial.toLaurent X) = _
    simp [overlapEval, axisUnit_value, axis, localMap]

private theorem reciprocalInv_at_axis (a b : R) :
    (reciprocalOpenIso a b).symm (localMap (infinityEquation a b) (axis (infinityEquation a b))) =
      (↑((axisUnit (finiteEquation a b))⁻¹) : ReciprocalOpen (finiteEquation a b)) := by
  simp [reciprocalOpenIso, infinityToFiniteOpen]

private theorem reciprocalInv_at_constant (a b c : R) :
    (reciprocalOpenIso a b).symm (localMap (infinityEquation a b) (chartConstants (infinityEquation a b) c)) =
      localMap (finiteEquation a b) (chartConstants (finiteEquation a b) c) := by
  simp [reciprocalOpenIso, infinityToFiniteOpen]
  rfl

private theorem overlapProjection_infinity (a b : R) :
    overlapProjection a b ≫ lineOverlapInfinity R =
      curveOverlapInfinity a b ≫ chartProjection (infinityEquation a b) := by
  unfold overlapProjection lineOverlapInfinity lineOverlapFinite curveOverlapInfinity chartProjection
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change overlapEval a b (LaurentPolynomial.invert (Polynomial.toLaurent (C c))) =
      (reciprocalOpenIso a b).symm (localMap _ (chartConstants _ c))
    rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C, overlapEval, LaurentPolynomial.eval₂_C,
      RingHom.comp_apply]
    exact (reciprocalInv_at_constant a b c).symm
  · change overlapEval a b (LaurentPolynomial.invert (Polynomial.toLaurent X)) =
      (reciprocalOpenIso a b).symm (localMap _ (axis _))
    rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T, overlapEval, LaurentPolynomial.eval₂_T,
      zpow_neg, zpow_one]
    exact (reciprocalInv_at_axis a b).symm

/-- The abscissa morphism on the glued double-cover model. -/
noncomputable def abscissaProjection (a b : R) : gluedCurve a b ⟶ gluedLine R :=
  pushout.desc (f := curveOverlapFinite a b) (g := curveOverlapInfinity a b)
    (chartProjection (finiteEquation a b) ≫ pushout.inl (lineOverlapFinite R) (lineOverlapInfinity R))
    (chartProjection (infinityEquation a b) ≫ pushout.inr (lineOverlapFinite R) (lineOverlapInfinity R)) (by
      rw [← Category.assoc, ← overlapProjection_finite, ← Category.assoc, ← overlapProjection_infinity]
      simp only [Category.assoc, pushout.condition])

@[reassoc, simp] theorem finiteChart_abscissaProjection (a b : R) :
    pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b) ≫ abscissaProjection a b =
      chartProjection (finiteEquation a b) ≫ pushout.inl (lineOverlapFinite R) (lineOverlapInfinity R) :=
  pushout.inl_desc _ _ _

@[reassoc, simp] theorem infinityChart_abscissaProjection (a b : R) :
    pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b) ≫ abscissaProjection a b =
      chartProjection (infinityEquation a b) ≫ pushout.inr (lineOverlapFinite R) (lineOverlapInfinity R) :=
  pushout.inr_desc _ _ _

/-- Two chart points in a pushout along open immersions agree exactly on the overlap. -/
theorem pushout_charts_eq_iff {U L M : Scheme.{u}} (f : U ⟶ L) (g : U ⟶ M)
    [IsOpenImmersion f] [IsOpenImmersion g] (x : L) (y : M) :
    pushout.inl f g x = pushout.inr f g y ↔ ∃ z : U, f z = x ∧ g z = y := by
  change (colimit.ι (span f g) WalkingSpan.left) x =
    (colimit.ι (span f g) WalkingSpan.right) y ↔ _
  rw [Scheme.IsLocallyDirected.ι_eq_ι_iff]
  constructor
  · rintro ⟨_, fl, fr, z, e₁, e₂⟩
    cases fl <;> cases fr
    exact ⟨z, e₁, e₂⟩
  · rintro ⟨z, e₁, e₂⟩
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, z, e₁, e₂⟩

/-- The two charts of a pushout along open immersions cover its underlying points. -/
theorem pushout_charts_cover {U L M : Scheme.{u}} (f : U ⟶ L) (g : U ⟶ M)
    [IsOpenImmersion f] [IsOpenImmersion g] (x : ↥(pushout (C := Scheme.{u}) f g)) :
    x ∈ Set.range (pushout.inl f g) ∨ x ∈ Set.range (pushout.inr f g) := by
  obtain ⟨i, z, rfl⟩ := (Scheme.IsLocallyDirected.openCover (span f g)).exists_eq x
  change colimit.ι (span f g) i z ∈ _ ∨ _
  cases i with
  | none =>
    left
    refine ⟨f z, ?_⟩
    change (colimit.ι (span f g) WalkingSpan.left) (f z) = _
    exact congrArg (fun m : U ⟶ (pushout f g : Scheme.{u}) => m z)
      (colimit.w (span f g) WalkingSpan.Hom.fst)
  | some i =>
    cases i
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr ⟨z, rfl⟩

private theorem chartProjection_preimage_overlap (rhs : R[X]) :
    chartProjection rhs ⁻¹' Set.range (lineOverlapFinite R) =
      Set.range (Spec.map (CommRingCat.ofHom (localMap rhs))) := by
  change (PrimeSpectrum.comap (AdjoinRoot.of (X^2-C rhs))) ⁻¹'
      Set.range (PrimeSpectrum.comap (algebraMap R[X] (LaurentPolynomial R))) =
    Set.range (PrimeSpectrum.comap (algebraMap (AbscissaChart rhs) (ReciprocalOpen rhs)))
  rw [PrimeSpectrum.localization_away_comap_range (LaurentPolynomial R) (X : R[X]),
    PrimeSpectrum.localization_away_comap_range (ReciprocalOpen rhs) (axis rhs)]
  rfl

private theorem range_comp_iso {U V X : Scheme.{u}} (g : U ⟶ V) [IsIso g] (f : V ⟶ X) :
    Set.range (g ≫ f) = Set.range f := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨g z, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨inv g z, ?_⟩
    change f ((inv g ≫ g) z) = f z
    rw [IsIso.inv_hom_id]
    rfl

private theorem chartProjection_preimage_infinity_overlap (a b : R) :
    chartProjection (infinityEquation a b) ⁻¹' Set.range (lineOverlapInfinity R) =
      Set.range (curveOverlapInfinity a b) := by
  unfold lineOverlapInfinity curveOverlapInfinity
  rw [range_comp_iso, range_comp_iso, chartProjection_preimage_overlap]

/-- The pushout inclusions agree on the points of the common scheme. -/
theorem pushout_condition_apply {U L M : Scheme.{u}} (f : U ⟶ L) (g : U ⟶ M)
    [HasPushout f g] (w : U) : pushout.inl f g (f w) = pushout.inr f g (g w) :=
  congrArg (fun m : U ⟶ (pushout f g : Scheme.{u}) => m w) pushout.condition

/-- The reciprocal chart can be restricted to the principal neighborhood
of the origin used in the plane-cubic comparison. -/
noncomputable def originChartToCurve (a b : R) :
    Spec (CommRingCat.of (QuarticOriginOpen a b)) ⟶ gluedCurve a b :=
  Spec.map (CommRingCat.ofHom (algebraMap (AbscissaChart (infinityEquation a b)) (QuarticOriginOpen a b))) ≫
    pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b)

instance (a b : R) : IsOpenImmersion (originChartToCurve a b) := by
  unfold originChartToCurve
  infer_instance

/-- The finite chart and the principal origin neighborhood cover the
entire glued curve. -/
theorem finite_origin_cover (a b : R) (p : gluedCurve a b) :
    p ∈ Set.range (pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b)) ∨
      p ∈ Set.range (originChartToCurve a b) := by
  rcases pushout_charts_cover (curveOverlapFinite a b) (curveOverlapInfinity a b) p with h | ⟨q, rfl⟩
  · exact Or.inl h
  by_cases ha : axis (infinityEquation a b) ∈ (q : PrimeSpectrum _).asIdeal
  · right
    have hf : quarticFactor a b ∉ (q : PrimeSpectrum _).asIdeal := by
      intro hc
      have h₂ := q.asIdeal.mul_mem_left (chartConstants (infinityEquation a b) a)
        (q.asIdeal.pow_mem_of_mem ha 2 (by decide))
      have h₃ := q.asIdeal.mul_mem_left (chartConstants (infinityEquation a b) b)
        (q.asIdeal.pow_mem_of_mem ha 3 (by decide))
      rw [quarticFactor_eq] at hc
      have hn := q.asIdeal.sub_mem (q.asIdeal.sub_mem hc h₃) h₂
      simp only [add_sub_cancel_right] at hn
      exact q.isPrime.one_notMem hn
    have mem : (q : PrimeSpectrum _) ∈ Set.range
        (PrimeSpectrum.comap (algebraMap (AbscissaChart (infinityEquation a b)) (QuarticOriginOpen a b))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ (quarticFactor a b)]
      exact hf
    rcases mem with ⟨s, hs⟩
    exact ⟨s, congrArg (fun x : Spec (CommRingCat.of (AbscissaChart (infinityEquation a b))) =>
      pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b) x) hs⟩
  · left
    have mem : q ∈ Set.range (curveOverlapInfinity a b) := by
      unfold curveOverlapInfinity
      rw [range_comp_iso]
      change (q : PrimeSpectrum _) ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (AbscissaChart (infinityEquation a b)) (ReciprocalOpen (infinityEquation a b))))
      rw [PrimeSpectrum.localization_away_comap_range _ (axis (infinityEquation a b))]
      exact ha
    obtain ⟨s, rfl⟩ := mem
    exact ⟨curveOverlapFinite a b s, pushout_condition_apply _ _ _⟩

/-- The finite chart of the global projection is the quadratic affine
projection, as a cartesian square of schemes. -/
theorem finiteChart_projection_isPullback (a b : R) :
    IsPullback (chartProjection (finiteEquation a b))
      (pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b))
      (pushout.inl (lineOverlapFinite R) (lineOverlapInfinity R)) (abscissaProjection a b) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (finiteChart_abscissaProjection a b)
  apply TopologicalSpace.Opens.ext
  ext x
  change abscissaProjection a b x ∈ Set.range (pushout.inl (lineOverlapFinite R) (lineOverlapInfinity R)) ↔
    x ∈ Set.range (pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b))
  constructor
  · rintro ⟨y, hy⟩
    rcases pushout_charts_cover (curveOverlapFinite a b) (curveOverlapInfinity a b) x with hx | ⟨z, rfl⟩
    · exact hx
    · have eq := hy
      rw [← Scheme.Hom.comp_apply, infinityChart_abscissaProjection, Scheme.Hom.comp_apply] at eq
      obtain ⟨u, _, hu⟩ := (pushout_charts_eq_iff _ _ _ _).mp eq
      have hz : z ∈ Set.range (curveOverlapInfinity a b) := by
        rw [← chartProjection_preimage_infinity_overlap]
        exact ⟨u, hu⟩
      obtain ⟨w, rfl⟩ := hz
      exact ⟨curveOverlapFinite a b w, pushout_condition_apply _ _ w⟩
  · rintro ⟨z, rfl⟩
    refine ⟨chartProjection (finiteEquation a b) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, finiteChart_abscissaProjection]

/-- The reciprocal chart gives the second cartesian square. -/
theorem infinityChart_projection_isPullback (a b : R) :
    IsPullback (chartProjection (infinityEquation a b))
      (pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b))
      (pushout.inr (lineOverlapFinite R) (lineOverlapInfinity R)) (abscissaProjection a b) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (infinityChart_abscissaProjection a b)
  apply TopologicalSpace.Opens.ext
  ext x
  change abscissaProjection a b x ∈ Set.range (pushout.inr (lineOverlapFinite R) (lineOverlapInfinity R)) ↔
    x ∈ Set.range (pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b))
  constructor
  · rintro ⟨y, hy⟩
    rcases pushout_charts_cover (curveOverlapFinite a b) (curveOverlapInfinity a b) x with ⟨z, rfl⟩ | hx
    · have eq := hy
      rw [← Scheme.Hom.comp_apply, finiteChart_abscissaProjection, Scheme.Hom.comp_apply] at eq
      obtain ⟨u, hu, _⟩ := (pushout_charts_eq_iff _ _ _ _).mp eq.symm
      have hz : z ∈ Set.range (curveOverlapFinite a b) := by
        rw [curveOverlapFinite, ← chartProjection_preimage_overlap]
        exact ⟨u, hu⟩
      obtain ⟨w, rfl⟩ := hz
      exact ⟨curveOverlapInfinity a b w, (pushout_condition_apply _ _ w).symm⟩
    · exact hx
  · rintro ⟨z, rfl⟩
    refine ⟨chartProjection (infinityEquation a b) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, infinityChart_abscissaProjection]

/-- The two affine charts of the glued projective line. -/
noncomputable def lineCover (R : Type u) [CommRing R] : (gluedLine R).OpenCover where
  I₀ := Bool
  X _ := Spec (CommRingCat.of R[X])
  f
    | false => pushout.inl (lineOverlapFinite R) (lineOverlapInfinity R)
    | true => pushout.inr (lineOverlapFinite R) (lineOverlapInfinity R)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => ?_⟩
    · rcases pushout_charts_cover (lineOverlapFinite R) (lineOverlapInfinity R) x with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    · cases i <;> infer_instance

/-- A property local on the target can be checked on the two chart projections. -/
theorem abscissaProjection_of_charts
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] (a b : R)
    (finite : P (chartProjection (finiteEquation a b)))
    (infinity : P (chartProjection (infinityEquation a b))) : P (abscissaProjection a b) := by
  apply IsZariskiLocalAtTarget.of_openCover (lineCover R)
  intro i
  cases i
  · change P (pullback.snd (abscissaProjection a b) (pushout.inl (lineOverlapFinite R) (lineOverlapInfinity R)))
    rw [← MorphismProperty.cancel_left_of_respectsIso P (finiteChart_projection_isPullback a b).flip.isoPullback.hom,
      IsPullback.isoPullback_hom_snd]
    exact finite
  · change P (pullback.snd (abscissaProjection a b) (pushout.inr (lineOverlapFinite R) (lineOverlapInfinity R)))
    rw [← MorphismProperty.cancel_left_of_respectsIso P (infinityChart_projection_isPullback a b).flip.isoPullback.hom,
      IsPullback.isoPullback_hom_snd]
    exact infinity

set_option backward.isDefEq.respectTransparency false in
theorem abscissaProjection_finite [Nontrivial R] (a b : R) : IsFinite (abscissaProjection a b) :=
  abscissaProjection_of_charts (@IsFinite.{u}) a b (chartProjection_finite _) (chartProjection_finite _)

set_option backward.isDefEq.respectTransparency false in
theorem abscissaProjection_surjective [Nontrivial R] (a b : R) : Surjective (abscissaProjection a b) :=
  abscissaProjection_of_charts (@Surjective.{u}) a b (chartProjection_surjective _) (chartProjection_surjective _)

set_option backward.isDefEq.respectTransparency false in
theorem abscissaProjection_flat [Nontrivial R] (a b : R) : Flat (abscissaProjection a b) :=
  abscissaProjection_of_charts (@Flat.{u}) a b (chartProjection_flat _) (chartProjection_flat _)

variable (R) in
/-- The structure morphism of the glued line, induced by constants in its charts. -/
noncomputable def gluedLineStructure : gluedLine R ⟶ Spec (CommRingCat.of R) :=
  let chart := Spec.map (CommRingCat.ofHom (C : R →+* R[X]))
  pushout.desc chart chart (by
    dsimp only [chart]
    unfold lineOverlapInfinity lineOverlapFinite
    simp only [← Spec.map_comp]
    apply congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of (LaurentPolynomial R) => Spec.map f)
    apply CommRingCat.hom_ext
    ext c
    simp [Polynomial.toLaurent_C])

@[reassoc, simp]
theorem finiteChart_gluedLineStructure (R : Type u) [CommRing R] :
    pushout.inl (lineOverlapFinite R) (lineOverlapInfinity R) ≫ gluedLineStructure R =
      Spec.map (CommRingCat.ofHom (C : R →+* R[X])) := by
  rw [gluedLineStructure, pushout.inl_desc]

@[reassoc, simp]
theorem infinityChart_gluedLineStructure (R : Type u) [CommRing R] :
    pushout.inr (lineOverlapFinite R) (lineOverlapInfinity R) ≫ gluedLineStructure R =
      Spec.map (CommRingCat.ofHom (C : R →+* R[X])) := by
  rw [gluedLineStructure, pushout.inr_desc]

set_option backward.isDefEq.respectTransparency false in
/-- The glued line is locally of finite type over the coefficient ring. -/
theorem gluedLineStructure_locallyOfFiniteType (R : Type u) [CommRing R] :
    LocallyOfFiniteType (gluedLineStructure R) := by
  apply IsZariskiLocalAtSource.of_openCover (lineCover R)
  intro i
  have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (C : R →+* R[X]))) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType R R[X])
  cases i
  · change LocallyOfFiniteType (pushout.inl (lineOverlapFinite R) (lineOverlapInfinity R) ≫ gluedLineStructure R)
    rwa [finiteChart_gluedLineStructure]
  · change LocallyOfFiniteType (pushout.inr (lineOverlapFinite R) (lineOverlapInfinity R) ≫ gluedLineStructure R)
    rwa [infinityChart_gluedLineStructure]

/-- The structure morphism of the glued double cover. -/
noncomputable def gluedCurveStructure (a b : R) : gluedCurve a b ⟶ Spec (CommRingCat.of R) :=
  abscissaProjection a b ≫ gluedLineStructure R

theorem gluedCurveStructure_eq (a b : R) :
    gluedCurveStructure a b = abscissaProjection a b ≫ gluedLineStructure R := by
  unfold gluedCurveStructure
  rfl

/-- The glued curve is locally of finite type over the coefficient ring. -/
theorem gluedCurveStructure_locallyOfFiniteType [Nontrivial R] (a b : R) :
    LocallyOfFiniteType (gluedCurveStructure a b) := by
  rw [gluedCurveStructure]
  have := abscissaProjection_finite a b
  have := gluedLineStructure_locallyOfFiniteType R
  infer_instance

@[reassoc, simp]
theorem finiteChart_gluedCurveStructure (a b : R) :
    pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b) ≫ gluedCurveStructure a b =
      Spec.map (CommRingCat.ofHom (chartConstants (finiteEquation a b))) := by
  rw [gluedCurveStructure, finiteChart_abscissaProjection_assoc, finiteChart_gluedLineStructure]
  rw [chartProjection, ← Spec.map_comp]
  rfl

@[reassoc, simp]
theorem infinityChart_gluedCurveStructure (a b : R) :
    pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b) ≫ gluedCurveStructure a b =
      Spec.map (CommRingCat.ofHom (chartConstants (infinityEquation a b))) := by
  rw [gluedCurveStructure, infinityChart_abscissaProjection_assoc, infinityChart_gluedLineStructure]
  rw [chartProjection, ← Spec.map_comp]
  rfl

section RationalPoints

variable {K : Type u} [Field K]

private theorem chartHom_coordinates {rhs : K[X]} (f : AbscissaChart rhs →+* K)
    (constants : ∀ c, f (chartConstants rhs c) = c) :
    f (ordinate rhs)^2 = rhs.eval₂ (RingHom.id K) (f (axis rhs)) := by
  let g := f.comp (AdjoinRoot.of (X^2-C rhs))
  have hg : g = eval₂RingHom (RingHom.id K) (f (axis rhs)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simpa [g, chartConstants] using constants c
    · simp [g, axis]
  rw [← map_pow, ordinate_square]
  change g rhs = _
  rw [hg]
  rfl

private theorem chartHom_of_coordinates {rhs : K[X]} (f : AbscissaChart rhs →+* K)
    (constants : ∀ c, f (chartConstants rhs c) = c) :
    f = chartHom rhs (RingHom.id K) (f (axis rhs)) (f (ordinate rhs))
      (chartHom_coordinates f constants) := by
  apply chartHom_ext <;> simp [constants]

private theorem affinePoint_constants {rhs : K[X]}
    {q : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (AbscissaChart rhs))}
    (over : q ≫ Spec.map (CommRingCat.ofHom (chartConstants rhs)) = 𝟙 _) :
    ∀ c, (Spec.preimage q).hom (chartConstants rhs c) = c := by
  have e := congrArg Spec.preimage over
  rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at e
  intro c
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom e) c

/-- The scheme point with the given affine coordinates on the short Weierstrass equation. -/
@[expose] noncomputable def affineRationalPoint (a b x y : K) (h : y^2 = x^3+a*x+b) :
    Spec (CommRingCat.of K) ⟶ gluedCurve a b :=
  Spec.map (CommRingCat.ofHom (chartHom (finiteEquation a b) (RingHom.id K) x y
    (by simpa [finiteEquation] using h))) ≫
    pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b)

/-- The origin is the point `s = v = 0` of the reciprocal chart. -/
@[expose] noncomputable def originRationalPoint (a b : K) : Spec (CommRingCat.of K) ⟶ gluedCurve a b :=
  Spec.map (CommRingCat.ofHom (chartHom (infinityEquation a b) (RingHom.id K) 0 0
    (by simp [infinityEquation]))) ≫
    pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b)

noncomputable abbrev originEval (a b : K) : AbscissaChart (infinityEquation a b) →+* K :=
  chartHom (infinityEquation a b) (RingHom.id K) 0 0 (by simp)

@[simp] theorem originEval_quarticFactor (a b : K) : originEval a b (quarticFactor a b) = 1 := by
  rw [quarticFactor_eq]
  simp

noncomputable def originEvalOnQuarticOpen (a b : K) : QuarticOriginOpen a b →+* K :=
  IsLocalization.Away.lift (quarticFactor a b)
    (g := originEval a b) (by simp)

@[simp] theorem originEvalOnQuarticOpen_comp (a b : K) :
    (originEvalOnQuarticOpen a b).comp (algebraMap _ _) = originEval a b := by
  exact IsLocalization.Away.lift_comp (quarticFactor a b) _

theorem originEvalOnQuarticOpen_surjective (a b : K) :
    Function.Surjective (originEvalOnQuarticOpen a b) := by
  intro r
  refine ⟨algebraMap _ _ (chartConstants (infinityEquation a b) r), ?_⟩
  rw [← RingHom.comp_apply, originEvalOnQuarticOpen_comp]
  exact chartHom_constant ..

/-- In the neighborhood of the origin, the ideal of the abscissa at infinity
is the square of the ordinate ideal. -/
theorem quarticOpen_axisIdeal_eq_square (a b : K) :
    Ideal.span {algebraMap _ (QuarticOriginOpen a b) (axis (infinityEquation a b))} =
      Ideal.span {algebraMap _ (QuarticOriginOpen a b) (ordinate (infinityEquation a b))} ^ 2 := by
  exact infinity_axisIdeal_eq_square a b _ (IsLocalization.Away.algebraMap_isUnit (quarticFactor a b))

/-- The origin has local equation the ordinate on the localized reciprocal chart. -/
theorem ker_originEvalOnQuarticOpen (a b : K) : RingHom.ker (originEvalOnQuarticOpen a b) =
    Ideal.span {algebraMap _ (QuarticOriginOpen a b) (ordinate (infinityEquation a b))} := by
  let q := infinityEquation a b
  let j : AbscissaChart q →+* QuarticOriginOpen a b := algebraMap _ _
  let I : Ideal (QuarticOriginOpen a b) := Ideal.span {j (ordinate q)}
  let e := originEvalOnQuarticOpen a b
  let p := Ideal.Quotient.mk I
  let c := (p.comp j).comp (chartConstants q)
  have hv : j (ordinate q) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hx : j (axis q) ∈ I := by
    have h : j (axis q) ∈ Ideal.span {j (axis q)} := Ideal.subset_span (Set.mem_singleton _)
    have hsq : Ideal.span {j (axis q)} = I^2 := quarticOpen_axisIdeal_eq_square a b
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) (hsq ▸ h)
  have hq : p.comp j = c.comp (originEval a b) := by
    apply chartHom_ext
    · intro r
      change c r = c (originEval a b (chartConstants q r))
      rw [show originEval a b (chartConstants q r) = r from chartHom_constant ..]
    · change p (j (axis q)) = c (originEval a b (axis q))
      rw [show originEval a b (axis q) = 0 from chartHom_axis .., map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    · change p (j (ordinate q)) = c (originEval a b (ordinate q))
      rw [show originEval a b (ordinate q) = 0 from chartHom_ordinate .., map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hv
  have hp : p = c.comp e := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (quarticFactor a b))
    change p.comp j = (c.comp e).comp j
    rw [RingHom.comp_assoc, originEvalOnQuarticOpen_comp]
    exact hq
  change RingHom.ker e = I
  refine le_antisymm ?_ ?_
  · intro t ht
    change e t = 0 at ht
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p t = 0
    rw [hp, RingHom.comp_apply, ht, map_zero]
  · apply Ideal.span_le.mpr
    intro t ht
    obtain rfl := Set.mem_singleton_iff.mp ht
    change (e.comp j) (ordinate q) = 0
    rw [originEvalOnQuarticOpen_comp]
    exact chartHom_ordinate ..

/-- The localized evaluation represents the same rational point on the curve. -/
theorem originRationalPoint_factors_through_quarticOpen (a b : K) :
    Spec.map (CommRingCat.ofHom (originEvalOnQuarticOpen a b)) ≫ originChartToCurve a b =
      originRationalPoint a b := by
  rw [originChartToCurve, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    originEvalOnQuarticOpen_comp]
  rfl

/-- The point at infinity of the glued line is the zero of the reciprocal coordinate. -/
@[expose] noncomputable def lineInfinityRationalPoint : Spec (CommRingCat.of K) ⟶ gluedLine K :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫
    pushout.inr (lineOverlapFinite K) (lineOverlapInfinity K)

@[reassoc, simp] theorem lineInfinityRationalPoint_over :
    lineInfinityRationalPoint (K := K) ≫ gluedLineStructure K = 𝟙 _ := by
  rw [lineInfinityRationalPoint, Category.assoc, infinityChart_gluedLineStructure, ← Spec.map_comp,
    Spec.map_eq_id]
  apply CommRingCat.hom_ext
  exact RingHom.ext fun c => by simp

@[reassoc, simp] theorem originRationalPoint_abscissaProjection (a b : K) :
    originRationalPoint a b ≫ abscissaProjection a b = lineInfinityRationalPoint := by
  rw [originRationalPoint, Category.assoc, infinityChart_abscissaProjection, ← Category.assoc,
    chartProjection, ← Spec.map_comp, lineInfinityRationalPoint]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change originEval a b (chartConstants (infinityEquation a b) c) = (evalRingHom 0) (C c)
    rw [chartHom_constant]
    simp
  · change originEval a b (axis (infinityEquation a b)) = (evalRingHom 0) X
    rw [chartHom_axis]
    simp

theorem lineInfinityRationalPoint_notMem_finite :
    lineInfinityRationalPoint (K := K) (IsLocalRing.closedPoint K) ∉
      Set.range (pushout.inl (lineOverlapFinite K) (lineOverlapInfinity K)) := by
  rintro ⟨x, hx⟩
  let q := (Spec.map (CommRingCat.ofHom (evalRingHom (0 : K)))) (IsLocalRing.closedPoint K)
  change pushout.inl (lineOverlapFinite K) (lineOverlapInfinity K) x =
    pushout.inr (lineOverlapFinite K) (lineOverlapInfinity K) q at hx
  obtain ⟨s, -, hs⟩ := (pushout_charts_eq_iff _ _ _ _).mp hx
  have h : q ∈ Set.range (lineOverlapInfinity K) := ⟨s, hs⟩
  unfold lineOverlapInfinity at h
  rw [range_comp_iso] at h
  change (PrimeSpectrum.comap (evalRingHom (0 : K)) (IsLocalRing.closedPoint K)) ∈
    Set.range (PrimeSpectrum.comap (algebraMap K[X] (LaurentPolynomial K))) at h
  rw [PrimeSpectrum.localization_away_comap_range _ (X : K[X])] at h
  change (evalRingHom (0 : K)) X ∉ (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal at h
  exact h (by simp)

/-- The inverse image of the point at infinity is contained in the principal
origin neighborhood where the abscissa ideal is the square of the origin ideal. -/
theorem abscissaProjection_preimage_lineInfinity_subset (a b : K) :
    abscissaProjection a b ⁻¹' Set.range (lineInfinityRationalPoint (K := K)) ⊆
      Set.range (originChartToCurve a b) := by
  rintro p ⟨t, ht⟩
  rcases finite_origin_cover a b p with ⟨q, rfl⟩ | h
  · exfalso
    apply lineInfinityRationalPoint_notMem_finite (K := K)
    rw [← Subsingleton.elim t (IsLocalRing.closedPoint K), ht]
    refine ⟨chartProjection (finiteEquation a b) q, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, finiteChart_abscissaProjection]
  · exact h

@[reassoc] theorem originChartToCurve_abscissaProjection (a b : K) :
    originChartToCurve a b ≫ abscissaProjection a b =
      Spec.map (CommRingCat.ofHom
        ((algebraMap (AbscissaChart (infinityEquation a b)) (QuarticOriginOpen a b)).comp
          (AdjoinRoot.of (X^2 - C (infinityEquation a b))))) ≫
        pushout.inr (lineOverlapFinite K) (lineOverlapInfinity K) := by
  rw [originChartToCurve, Category.assoc, infinityChart_abscissaProjection, ← Category.assoc,
    chartProjection, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- The origin is the entire set-theoretic inverse image of infinity. -/
theorem abscissaProjection_preimage_lineInfinity (a b : K) :
    abscissaProjection a b ⁻¹' Set.range (lineInfinityRationalPoint (K := K)) =
      Set.range (originRationalPoint a b) := by
  let q := infinityEquation a b
  let j : AbscissaChart q →+* QuarticOriginOpen a b := algebraMap _ _
  let e := originEvalOnQuarticOpen a b
  let l := pushout.inr (lineOverlapFinite K) (lineOverlapInfinity K)
  let z := IsLocalRing.closedPoint K
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨s, rfl⟩ := abscissaProjection_preimage_lineInfinity_subset a b hp
    obtain ⟨t, ht⟩ := hp
    have hh := Subsingleton.elim t z
    subst t
    change lineInfinityRationalPoint z = abscissaProjection a b (originChartToCurve a b s) at ht
    rw [← Scheme.Hom.comp_apply, originChartToCurve_abscissaProjection] at ht
    have he : (PrimeSpectrum.comap (evalRingHom (0 : K)) z) =
        PrimeSpectrum.comap (j.comp (AdjoinRoot.of (X^2 - C q))) s :=
      l.isOpenEmbedding.injective ht
    have haxis : j (axis q) ∈ (s : PrimeSpectrum (QuarticOriginOpen a b)).asIdeal := by
      have hx : (X : K[X]) ∈ (PrimeSpectrum.comap (evalRingHom (0 : K)) z).asIdeal := by
        change evalRingHom 0 X ∈ z.asIdeal
        simp
      rw [he] at hx
      exact hx
    have hsAxis : Ideal.span {j (axis q)} ≤ s.asIdeal := Ideal.span_le.mpr (by simpa using haxis)
    have hsOrd : j (ordinate q) ∈ s.asIdeal := by
      rw [quarticOpen_axisIdeal_eq_square a b, Ideal.span_singleton_pow] at hsAxis
      exact s.isPrime.mem_of_pow_mem 2 (hsAxis (Ideal.subset_span (Set.mem_singleton _)))
    have hm : (RingHom.ker e).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective e (originEvalOnQuarticOpen_surjective a b)
    have hle : RingHom.ker e ≤ s.asIdeal := by
      change RingHom.ker (originEvalOnQuarticOpen a b) ≤ _
      rw [ker_originEvalOnQuarticOpen]
      exact Ideal.span_le.mpr (by simpa using hsOrd)
    have hs : s = PrimeSpectrum.comap e z := by
      apply PrimeSpectrum.ext
      change s.asIdeal = Ideal.comap e z.asIdeal
      rw [show z.asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
      exact (hm.eq_of_le s.isPrime.ne_top hle).symm
    refine ⟨z, ?_⟩
    rw [← originRationalPoint_factors_through_quarticOpen]
    change originChartToCurve a b (PrimeSpectrum.comap e z) = originChartToCurve a b s
    rw [hs]
  · rintro _ ⟨t, rfl⟩
    exact ⟨t, by rw [← Scheme.Hom.comp_apply, originRationalPoint_abscissaProjection]⟩

@[reassoc, simp]
theorem affineRationalPoint_over (a b x y : K) (h : y^2 = x^3+a*x+b) :
    affineRationalPoint a b x y h ≫ gluedCurveStructure a b = 𝟙 _ := by
  rw [affineRationalPoint, Category.assoc, finiteChart_gluedCurveStructure, ← Spec.map_comp, Spec.map_eq_id]
  apply CommRingCat.hom_ext
  ext c
  simp

@[reassoc, simp]
theorem originRationalPoint_over (a b : K) : originRationalPoint a b ≫ gluedCurveStructure a b = 𝟙 _ := by
  rw [originRationalPoint, Category.assoc, infinityChart_gluedCurveStructure, ← Spec.map_comp, Spec.map_eq_id]
  apply CommRingCat.hom_ext
  ext c
  simp

private theorem reciprocalPoint_in_overlap {a b : K}
    (f : AbscissaChart (infinityEquation a b) →+* K) :
    (Spec.map (CommRingCat.ofHom f)) (IsLocalRing.closedPoint K) ∈ Set.range (curveOverlapInfinity a b) ↔
      f (axis (infinityEquation a b)) ≠ 0 := by
  unfold curveOverlapInfinity
  rw [range_comp_iso]
  change (PrimeSpectrum.comap f (IsLocalRing.closedPoint K)) ∈
    Set.range (PrimeSpectrum.comap (algebraMap _ (ReciprocalOpen (infinityEquation a b)))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range _ (axis (infinityEquation a b))]
  change f (axis (infinityEquation a b)) ∉ (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal ↔ _
  rw [show (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot]
  rfl

private theorem originRationalPoint_notMem_finite (a b : K) :
    originRationalPoint a b (IsLocalRing.closedPoint K) ∉
      Set.range (pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b)) := by
  rintro ⟨x, hx⟩
  let f := chartHom (infinityEquation a b) (RingHom.id K) 0 0 (by simp [infinityEquation])
  change pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b) x =
    pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b)
      ((Spec.map (CommRingCat.ofHom f)) (IsLocalRing.closedPoint K)) at hx
  rw [pushout_charts_eq_iff] at hx
  obtain ⟨u, -, hu⟩ := hx
  have h := (reciprocalPoint_in_overlap f).mp ⟨u, hu⟩
  exact h (by simp [f])

private theorem point_factors_open {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (p : Spec (CommRingCat.of K) ⟶ X) (mem : p (IsLocalRing.closedPoint K) ∈ Set.range j) :
    ∃ q : Spec (CommRingCat.of K) ⟶ U, q ≫ j = p := by
  have h : Set.range p ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint K)]
  exact ⟨IsOpenImmersion.lift j p h, IsOpenImmersion.lift_fac j p h⟩

/-- Every rational point has unique affine coordinates or is the origin. This
uses the charts of the actual abscissa cover and holds over any field. -/
theorem rationalPoint_chart_cases (a b : K)
    (p : Spec (CommRingCat.of K) ⟶ gluedCurve a b) (over : p ≫ gluedCurveStructure a b = 𝟙 _) :
    (∃ (x y : K), ∃ h : y^2 = x^3+a*x+b, p = affineRationalPoint a b x y h) ∨ p = originRationalPoint a b := by
  by_cases h : p (IsLocalRing.closedPoint K) ∈ Set.range
      (pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b))
  · left
    obtain ⟨q, rfl⟩ := point_factors_open _ p h
    rw [Category.assoc, finiteChart_gluedCurveStructure] at over
    let f := (Spec.preimage q).hom
    have constants : ∀ c, f (chartConstants (finiteEquation a b) c) = c := affinePoint_constants over
    have eqn := chartHom_coordinates f constants
    refine ⟨f (axis _), f (ordinate _), by simpa [finiteEquation] using eqn, ?_⟩
    rw [affineRationalPoint, ← Spec.map_preimage q]
    congr 1
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact chartHom_of_coordinates f constants
  · right
    have hi := (pushout_charts_cover (curveOverlapFinite a b) (curveOverlapInfinity a b) _).resolve_left h
    obtain ⟨q, rfl⟩ := point_factors_open _ p hi
    rw [Category.assoc, infinityChart_gluedCurveStructure] at over
    let f := (Spec.preimage q).hom
    have constants : ∀ c, f (chartConstants (infinityEquation a b) c) = c := affinePoint_constants over
    have hx : f (axis (infinityEquation a b)) = 0 := by
      by_contra nonzero
      apply h
      have mem := (reciprocalPoint_in_overlap f).mpr nonzero
      rw [show Spec.map (CommRingCat.ofHom f) = q from Spec.map_preimage q] at mem
      obtain ⟨u, hu⟩ := mem
      change pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b)
        (q (IsLocalRing.closedPoint K)) ∈ _
      rw [← hu]
      exact ⟨curveOverlapFinite a b u, pushout_condition_apply _ _ u⟩
    have hy : f (ordinate (infinityEquation a b)) = 0 := by
      have eqn := chartHom_coordinates f constants
      rw [hx] at eqn
      simpa [infinityEquation] using eqn
    rw [originRationalPoint, ← Spec.map_preimage q]
    congr 1
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact chartHom_ext (by simpa using constants) (by simpa using hx) (by simpa using hy)

private theorem affineRationalPoint_coordinates {a b x y x' y' : K}
    {h : y^2 = x^3+a*x+b} {h' : y'^2 = x'^3+a*x'+b}
    (eq : affineRationalPoint a b x y h = affineRationalPoint a b x' y' h') :
    x = x' ∧ y = y' := by
  unfold affineRationalPoint at eq
  rw [cancel_mono] at eq
  have rings := congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
  constructor
  · simpa using RingHom.congr_fun rings (axis (finiteEquation a b))
  · simpa using RingHom.congr_fun rings (ordinate (finiteEquation a b))

private theorem affineRationalPoint_ne_origin (a b x y : K) (h : y^2 = x^3+a*x+b) :
    affineRationalPoint a b x y h ≠ originRationalPoint a b := by
  intro eq
  apply originRationalPoint_notMem_finite a b
  rw [← eq]
  exact ⟨(Spec.map (CommRingCat.ofHom (chartHom (finiteEquation a b) (RingHom.id K) x y
    (by simpa [finiteEquation] using h)))) (IsLocalRing.closedPoint K), rfl⟩

/-- The points of the glued cover over its base field are the solutions of
the affine Weierstrass equation together with the origin. -/
noncomputable def rationalPointEquiv (a b : K) :
    (Option {xy : K × K // xy.2^2 = xy.1^3+a*xy.1+b}) ≃
      {p : Spec (CommRingCat.of K) ⟶ gluedCurve a b // p ≫ gluedCurveStructure a b = 𝟙 _} := by
  let f : (Option {xy : K × K // xy.2^2 = xy.1^3+a*xy.1+b}) →
      {p : Spec (CommRingCat.of K) ⟶ gluedCurve a b // p ≫ gluedCurveStructure a b = 𝟙 _}
    | none => ⟨originRationalPoint a b, originRationalPoint_over a b⟩
    | some ⟨(x, y), h⟩ => ⟨affineRationalPoint a b x y h, affineRationalPoint_over a b x y h⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q e
    have eq := congrArg Subtype.val e
    rcases p with _ | ⟨⟨x, y⟩, h⟩ <;> rcases q with _ | ⟨⟨x', y'⟩, h'⟩
    · rfl
    · exact (affineRationalPoint_ne_origin a b x' y' h' eq.symm).elim
    · exact (affineRationalPoint_ne_origin a b x y h eq).elim
    · obtain ⟨rfl, rfl⟩ := affineRationalPoint_coordinates (h := h) (h' := h') eq
      rfl
  · intro ⟨p, hp⟩
    rcases rationalPoint_chart_cases a b p hp with ⟨x, y, h, eq⟩ | eq
    · exact ⟨some ⟨(x, y), h⟩, Subtype.ext eq.symm⟩
    · exact ⟨none, Subtype.ext eq.symm⟩

/-- The field-valued scheme points of the short Weierstrass model are the
points used in the Semaev resultant construction. -/
noncomputable def weierstrassRationalPointEquiv (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) : W.Point ≃
      {p : Spec (CommRingCat.of K) ⟶ gluedCurve W.a₄ W.a₆ //
        p ≫ gluedCurveStructure W.a₄ W.a₆ = 𝟙 _} :=
  W.pointEquiv.trans ((Equiv.subtypeEquivProp (by
    ext xy
    simp [W.equation_iff, short₁, short₂, short₃])).optionCongr.trans
    (rationalPointEquiv W.a₄ W.a₆))

/-- A finite coordinate is represented in the finite chart and infinity is
represented by the zero coordinate in the reciprocal chart. -/
@[expose]
noncomputable def lineRationalPoint : Option K → (Spec (CommRingCat.of K) ⟶ gluedLine K)
  | some x => Spec.map (CommRingCat.ofHom (evalRingHom x)) ≫
      pushout.inl (lineOverlapFinite K) (lineOverlapInfinity K)
  | none => Spec.map (CommRingCat.ofHom (evalRingHom (0 : K))) ≫
      pushout.inr (lineOverlapFinite K) (lineOverlapInfinity K)

theorem lineRationalPoint_some (x : K) :
    lineRationalPoint (some x) =
      Spec.map (CommRingCat.ofHom (evalRingHom x)) ≫
        pushout.inl (lineOverlapFinite K) (lineOverlapInfinity K) := rfl

theorem lineRationalPoint_none :
    lineRationalPoint (none : Option K) =
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : K))) ≫
        pushout.inr (lineOverlapFinite K) (lineOverlapInfinity K) := rfl

@[reassoc, simp]
theorem affineRationalPoint_abscissa (a b x y : K) (h : y^2 = x^3+a*x+b) :
    affineRationalPoint a b x y h ≫ abscissaProjection a b = lineRationalPoint (some x) := by
  rw [affineRationalPoint, Category.assoc, finiteChart_abscissaProjection, ← Category.assoc,
    chartProjection, ← Spec.map_comp, lineRationalPoint]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    simpa [chartConstants, Polynomial.coe_evalRingHom] using
      chartHom_constant (finiteEquation a b) (RingHom.id K) x y (by simpa [finiteEquation] using h) c
  · simpa [axis, Polynomial.coe_evalRingHom] using
      chartHom_axis (finiteEquation a b) (RingHom.id K) x y (by simpa [finiteEquation] using h)

@[reassoc, simp]
theorem originRationalPoint_abscissa (a b : K) :
    originRationalPoint a b ≫ abscissaProjection a b = lineRationalPoint (none : Option K) := by
  rw [originRationalPoint, Category.assoc, infinityChart_abscissaProjection, ← Category.assoc,
    chartProjection, ← Spec.map_comp, lineRationalPoint]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    simpa [chartConstants, Polynomial.coe_evalRingHom] using
      chartHom_constant (infinityEquation a b) (RingHom.id K) 0 0 (by simp [infinityEquation]) c
  · simpa [axis, Polynomial.coe_evalRingHom] using
      chartHom_axis (infinityEquation a b) (RingHom.id K) 0 0 (by simp [infinityEquation])

/-- The double cover sends the scheme point attached to a Mathlib point to its
projective abscissa. The identity uses the reciprocal chart. -/
theorem weierstrassRationalPointEquiv_abscissa (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) (P : W.Point) :
    (weierstrassRationalPointEquiv W short₁ short₂ short₃ P).val ≫ abscissaProjection W.a₄ W.a₆ =
      lineRationalPoint ((W.pointEquiv P : Option _).map (fun p => p.val.1)) := by
  cases P with
  | zero =>
    change originRationalPoint W.a₄ W.a₆ ≫ abscissaProjection W.a₄ W.a₆ = _
    exact originRationalPoint_abscissa _ _
  | some x y nonsing =>
    have h : W.Equation x y := WeierstrassCurve.Affine.equation_iff_nonsingular.mpr nonsing
    have h' : y^2 = x^3+W.a₄*x+W.a₆ := by simpa [W.equation_iff, short₁, short₂, short₃] using h
    change affineRationalPoint W.a₄ W.a₆ x y h' ≫ abscissaProjection W.a₄ W.a₆ =
      lineRationalPoint (some x)
    exact affineRationalPoint_abscissa _ _ _ _ _

/-- The usual short equation for a nonsingular point of the affine model. -/
theorem weierstrass_nonsingular_on_shortEquation (W : WeierstrassCurve.Affine K)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    {x y : K} (h : W.Nonsingular x y) : y^2 = x^3+W.a₄*x+W.a₆ := by
  simpa [W.equation_iff, short₁, short₂, short₃] using h.left

@[simp]
theorem weierstrassRationalPointEquiv_some (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    {x y : K} (h : W.Nonsingular x y) :
    (weierstrassRationalPointEquiv W short₁ short₂ short₃ (.some x y h)).val =
      affineRationalPoint W.a₄ W.a₆ x y (weierstrass_nonsingular_on_shortEquation W short₁ short₂ short₃ h) := by
  unfold weierstrassRationalPointEquiv
  rfl

@[simp]
theorem weierstrassRationalPointEquiv_zero (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) :
    (weierstrassRationalPointEquiv W short₁ short₂ short₃ (0 : W.Point)).val =
      originRationalPoint W.a₄ W.a₆ := by
  unfold weierstrassRationalPointEquiv
  rfl

end RationalPoints

end Gluing

end SemaevGeometry.Abscissa
