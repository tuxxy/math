module

public import SemaevAbscissa

/-!
# Negation and the zero section on the short Weierstrass model

The abscissa stays fixed, and the ordinate changes sign on each chart.
The chart maps agree along the reciprocal overlap.
-/

public section

namespace SemaevGeometry.Abscissa

open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {R : Type u} [CommRing R]

private noncomputable def finiteNeg (a b : R) : AbscissaChart (finiteEquation a b) →+* AbscissaChart (finiteEquation a b) :=
  chartHom (finiteEquation a b) (chartConstants (finiteEquation a b)) (axis (finiteEquation a b))
    (-ordinate (finiteEquation a b)) (by simpa using ordinate_square_finite a b)

private noncomputable def infinityNeg (a b : R) : AbscissaChart (infinityEquation a b) →+* AbscissaChart (infinityEquation a b) :=
  chartHom (infinityEquation a b) (chartConstants (infinityEquation a b)) (axis (infinityEquation a b))
    (-ordinate (infinityEquation a b)) (by simpa using ordinate_square_infinity a b)

private noncomputable abbrev localize (a b : R) :
    AbscissaChart (finiteEquation a b) →+* ReciprocalOpen (finiteEquation a b) := algebraMap _ _

private noncomputable def reciprocalNeg (a b : R) : ReciprocalOpen (finiteEquation a b) →+* ReciprocalOpen (finiteEquation a b) :=
  IsLocalization.Away.lift (axis (finiteEquation a b)) (g := (localize a b).comp (finiteNeg a b))
    (by simpa [finiteNeg, axisUnit_value] using (axisUnit (finiteEquation a b)).isUnit)

@[simp] private theorem reciprocalNeg_localize (a b : R) (z : AbscissaChart (finiteEquation a b)) :
    reciprocalNeg a b (localize a b z) = localize a b (finiteNeg a b z) :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] private theorem reciprocalNeg_inverse (a b : R) :
    reciprocalNeg a b ↑((axisUnit (finiteEquation a b))⁻¹) =
      ↑((axisUnit (finiteEquation a b))⁻¹) := by
  let unitMap := Units.map (reciprocalNeg a b).toMonoidHom
  have fixed : unitMap (axisUnit (finiteEquation a b)) = axisUnit (finiteEquation a b) := by
    apply Units.ext
    change reciprocalNeg a b ↑(axisUnit (finiteEquation a b)) = ↑(axisUnit (finiteEquation a b))
    simp [axisUnit_value, finiteNeg]
  change (↑(unitMap ((axisUnit (finiteEquation a b))⁻¹)) : ReciprocalOpen (finiteEquation a b)) = _
  rw [map_inv, fixed]

private theorem reciprocalNeg_comp_infinity (a b : R) :
    (reciprocalNeg a b).comp (infinityToFiniteOpen a b) = (infinityToFiniteOpen a b).comp (infinityNeg a b) := by
  apply chartHom_ext
  · intro c
    simp [infinityNeg, finiteNeg]
  · simp [infinityNeg]
  · simp [infinityNeg, finiteNeg]

private noncomputable def finiteNegMorphism (a b : R) := Spec.map (CommRingCat.ofHom (finiteNeg a b))
private noncomputable def infinityNegMorphism (a b : R) := Spec.map (CommRingCat.ofHom (infinityNeg a b))
private noncomputable def reciprocalNegMorphism (a b : R) := Spec.map (CommRingCat.ofHom (reciprocalNeg a b))

private theorem negation_overlapFinite (a b : R) :
    curveOverlapFinite a b ≫ finiteNegMorphism a b = reciprocalNegMorphism a b ≫ curveOverlapFinite a b := by
  rw [finiteNegMorphism, reciprocalNegMorphism, curveOverlapFinite_eq_specMap, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact (reciprocalNeg_localize a b z).symm

private theorem negation_overlapInfinity (a b : R) :
    curveOverlapInfinity a b ≫ infinityNegMorphism a b = reciprocalNegMorphism a b ≫ curveOverlapInfinity a b := by
  rw [infinityNegMorphism, reciprocalNegMorphism, curveOverlapInfinity_eq_specMap, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f : AbscissaChart (infinityEquation a b) →+* ReciprocalOpen (finiteEquation a b) =>
    Spec.map (CommRingCat.ofHom f)) (reciprocalNeg_comp_infinity a b).symm

/-- Negation as a morphism on the glued short Weierstrass model. -/
noncomputable def curveNegation (a b : R) : gluedCurve a b ⟶ gluedCurve a b :=
  pushout.desc
    (finiteNegMorphism a b ≫ pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b))
    (infinityNegMorphism a b ≫ pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b))
    (by
      rw [← Category.assoc, ← Category.assoc, negation_overlapFinite, negation_overlapInfinity,
        Category.assoc, Category.assoc, pushout.condition])

private theorem negationChart_finite (a b : R) :
    pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b) ≫ curveNegation a b =
      finiteNegMorphism a b ≫ pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b) := by
  rw [curveNegation, pushout.inl_desc]

private theorem negationChart_infinity (a b : R) :
    pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b) ≫ curveNegation a b =
      infinityNegMorphism a b ≫ pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b) := by
  rw [curveNegation, pushout.inr_desc]

@[reassoc, simp]
theorem curveNegation_over (a b : R) : curveNegation a b ≫ gluedCurveStructure a b = gluedCurveStructure a b := by
  apply pushout.hom_ext
  · rw [← Category.assoc, negationChart_finite, Category.assoc, finiteChart_gluedCurveStructure,
      finiteNegMorphism, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact chartHom_constant ..
  · rw [← Category.assoc, negationChart_infinity, Category.assoc, infinityChart_gluedCurveStructure,
      infinityNegMorphism, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact chartHom_constant ..

section RationalPoints

variable {K : Type u} [Field K]

/-- Negation sends the finite point `(x,y)` to `(x,-y)`. -/
theorem curveNegation_affine (a b x y : K) (h : y^2 = x^3+a*x+b) :
    affineRationalPoint a b x y h ≫ curveNegation a b =
      affineRationalPoint a b x (-y) (by simpa using h) := by
  rw [affineRationalPoint, Category.assoc, negationChart_finite, finiteNegMorphism, ← Category.assoc,
    ← Spec.map_comp, affineRationalPoint]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply chartHom_ext
  · intro c
    change chartHom (finiteEquation a b) (RingHom.id K) x y _ (finiteNeg a b
      (chartConstants (finiteEquation a b) c)) = _
    simp [finiteNeg]
  · change chartHom (finiteEquation a b) (RingHom.id K) x y _ (finiteNeg a b (axis (finiteEquation a b))) = _
    simp [finiteNeg]
  · change chartHom (finiteEquation a b) (RingHom.id K) x y _ (finiteNeg a b (ordinate (finiteEquation a b))) = _
    simp [finiteNeg]

@[reassoc, simp]
theorem curveNegation_origin (a b : K) :
    originRationalPoint a b ≫ curveNegation a b = originRationalPoint a b := by
  simp only [originRationalPoint, Category.assoc, negationChart_infinity, infinityNegMorphism]
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply chartHom_ext
  · intro c
    change chartHom (infinityEquation a b) (RingHom.id K) 0 0 _ (infinityNeg a b
      (chartConstants (infinityEquation a b) c)) = _
    simp [infinityNeg]
  · change chartHom (infinityEquation a b) (RingHom.id K) 0 0 _ (infinityNeg a b (axis (infinityEquation a b))) = _
    simp [infinityNeg]
  · change chartHom (infinityEquation a b) (RingHom.id K) 0 0 _ (infinityNeg a b (ordinate (infinityEquation a b))) = _
    simp [infinityNeg]

/-- The negation morphism realizes Mathlib's point group negation. -/
theorem curveNegation_weierstrass (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) (P : W.Point) :
    (weierstrassRationalPointEquiv W short₁ short₂ short₃ P).val ≫ curveNegation W.a₄ W.a₆ =
      (weierstrassRationalPointEquiv W short₁ short₂ short₃ (-P)).val := by
  cases P with
  | zero =>
    change (weierstrassRationalPointEquiv W short₁ short₂ short₃ (0 : W.Point)).val ≫
      curveNegation W.a₄ W.a₆ =
      (weierstrassRationalPointEquiv W short₁ short₂ short₃ (-(0 : W.Point))).val
    simp
  | some x y h =>
    simp only [WeierstrassCurve.Affine.Point.neg_some, weierstrassRationalPointEquiv_some]
    have hneg : W.negY x y = -y := by simp [WeierstrassCurve.Affine.negY, short₁, short₃]
    rw [curveNegation_affine]
    have move (t t' : K) (e : t = t') (ht : t^2 = x^3+W.a₄*x+W.a₆) (ht' : t'^2 = x^3+W.a₄*x+W.a₆) :
        affineRationalPoint W.a₄ W.a₆ x t ht = affineRationalPoint W.a₄ W.a₆ x t' ht' := by
      subst t'
      rfl
    exact move _ _ hneg.symm _ _

end RationalPoints

section OverModel

open scoped MonoidalCategory

variable {K : Type u} [Field K]

/-- The zero section of the glued short Weierstrass model. -/
noncomputable def curveOriginOver (a b : K) :
    (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ (Over.mk (gluedCurveStructure a b)) :=
  Over.homMk (originRationalPoint a b) (originRationalPoint_over a b)

/-- Negation over the coefficient field. -/
noncomputable def curveNegationOver (a b : K) : (Over.mk (gluedCurveStructure a b)) ⟶ (Over.mk (gluedCurveStructure a b)) :=
  Over.homMk (curveNegation a b) (curveNegation_over a b)

@[simp]
theorem curveOriginOver_left (a b : K) :
    (curveOriginOver a b).left = originRationalPoint a b := by
  unfold curveOriginOver
  rfl

@[simp]
theorem curveNegationOver_left (a b : K) :
    (curveNegationOver a b).left = curveNegation a b := by
  unfold curveNegationOver
  rfl

/-- The concrete short Weierstrass model over its coefficient field. -/
@[expose]
noncomputable def curveOverBase (a b : K) : Over (Spec (CommRingCat.of K)) :=
  Over.mk (gluedCurveStructure a b)

/-- The rational-point identification in the over category used to construct
scheme-theoretic signed-sum fibres. -/
noncomputable def weierstrassOverPointEquiv (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) :
    W.Point ≃ ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ curveOverBase W.a₄ W.a₆) :=
  (weierstrassRationalPointEquiv W short₁ short₂ short₃).trans
  { toFun := fun p => Over.homMk p.val p.property
    invFun := fun p => ⟨p.left, Over.w p⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Over.OverMorphism.ext rfl }

@[simp]
theorem weierstrassOverPointEquiv_left (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) (P : W.Point) :
    (weierstrassOverPointEquiv W short₁ short₂ short₃ P).left =
      (weierstrassRationalPointEquiv W short₁ short₂ short₃ P).val := by
  unfold weierstrassOverPointEquiv
  rfl

end OverModel

end SemaevGeometry.Abscissa
