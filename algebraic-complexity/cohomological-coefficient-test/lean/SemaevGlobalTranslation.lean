module

public import SemaevWeightedCurve
import SemaevTwoTorsionTranslation

/-!
# Two-torsion translation on the glued curve

The coordinate formula is homogeneous of weights `(1,2,1)`, so the
morphisms constructed on the two charts agree on their reciprocal overlap.
-/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {a b : R}

namespace WeightedCoordinates

variable (c : WeightedCoordinates a b S)

/-- The weighted formula for translation by the finite point `(α,0)`. -/
abbrev translate (α : R) (root : α^3 + a*α + b = 0) : WeightedCoordinates a b S where
  base := c.base
  x := c.base α * (c.x - c.base α*c.z) + c.base (3*α^2+a)*c.z
  y := -c.base (3*α^2+a)*c.y
  z := c.x - c.base α*c.z
  equation := by
    have h : (c.base α)^3 + c.base a*c.base α + c.base b = 0 := by
      simpa only [map_add, map_mul, map_pow, map_zero] using congrArg c.base root
    have he := twoTorsion_translation_cubic (c.base a) (c.base b) (c.base α) c.x c.z h
    dsimp at he
    have hβ : c.base (3*α^2+a) = 3*(c.base α)^2+c.base a := by
      rw [map_add, map_mul, map_pow, map_ofNat]
    rw [hβ, mul_pow, neg_sq, c.equation]
    simpa only [mul_assoc] using he.symm

theorem span_translate (α : R) (root : α^3 + a*α + b = 0)
    (beta : IsUnit (3*α^2+a)) (span : Ideal.span {c.x, c.z} = ⊤) :
    Ideal.span {(c.translate α root).x, (c.translate α root).z} = ⊤ := by
  let d := c.translate α root
  let I := Ideal.span {d.x, d.z}
  change I = ⊤
  suffices h : Ideal.span {c.x, c.z} ≤ I by
    rw [span] at h
    exact top_le_iff.mp h
  apply Ideal.span_le.mpr
  have hdx : d.x ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hdz : d.z ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨u, hu⟩ := beta.map c.base
  have hm : (u : S)*c.z ∈ I := by
    convert I.sub_mem hdx (I.mul_mem_left (c.base α) hdz) using 1
    simp only [hu, d]
    ring
  have hz : c.z ∈ I := by
    have h := I.mul_mem_left (↑u⁻¹ : S) hm
    simpa [← mul_assoc] using h
  have hx : c.x ∈ I := by
    simpa [d] using I.add_mem hdz (I.mul_mem_left (c.base α) hz)
  rw [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hx, hz⟩

theorem translate_map (α : R) (root : α^3 + a*α + b = 0) (f : S →+* T) :
    (c.translate α root).map f = (c.map f).translate α root := by
  apply WeightedCoordinates.ext
  · rfl
  · simp only [map_add, map_sub, map_mul, RingHom.comp_apply]
  · simp only [map_neg, map_mul, RingHom.comp_apply]
  · simp only [map_sub, map_mul, RingHom.comp_apply]

theorem translate_scale (α : R) (root : α^3 + a*α + b = 0) (w : Sˣ) :
    (c.scale w).translate α root = (c.translate α root).scale w := by
  apply WeightedCoordinates.ext
  · rfl
  · change c.base α * (_ - _) + _ * _ = (w : S) * (_ + _)
    ring
  · change -_ * ((w : S)^2 * c.y) = (w : S)^2 * (-_ * c.y)
    ring
  · change (w : S)*c.x - c.base α*((w : S)*c.z) =
      (w : S)*(c.x-c.base α*c.z)
    ring

end WeightedCoordinates

noncomputable abbrev finiteCoordinates (a b : R) :
    WeightedCoordinates a b (AbscissaChart (finiteEquation a b)) where
  base := chartConstants (finiteEquation a b)
  x := axis (finiteEquation a b)
  y := ordinate (finiteEquation a b)
  z := 1
  equation := by simpa only [one_pow, mul_one, one_mul] using ordinate_square_finite a b

noncomputable abbrev infinityCoordinates (a b : R) :
    WeightedCoordinates a b (AbscissaChart (infinityEquation a b)) where
  base := chartConstants (infinityEquation a b)
  x := 1
  y := ordinate (infinityEquation a b)
  z := axis (infinityEquation a b)
  equation := by
    rw [ordinate_square_infinity]
    ring

private theorem finiteCoordinates_span (a b : R) :
    Ideal.span {(finiteCoordinates a b).x, (finiteCoordinates a b).z} = ⊤ := by
  rw [Ideal.span_insert, show (finiteCoordinates a b).z = 1 from rfl,
    Ideal.span_singleton_one, sup_top_eq]

private theorem infinityCoordinates_span (a b : R) :
    Ideal.span {(infinityCoordinates a b).x, (infinityCoordinates a b).z} = ⊤ := by
  rw [Ideal.span_insert, show (infinityCoordinates a b).x = 1 from rfl,
    Ideal.span_singleton_one, top_sup_eq]

private theorem coordinates_overlap (a b : R) :
    ((finiteCoordinates a b).map (algebraMap _ (ReciprocalOpen (finiteEquation a b)))).scale
      (axisUnit (finiteEquation a b))⁻¹ =
        (infinityCoordinates a b).map (infinityToFiniteOpen a b) := by
  apply WeightedCoordinates.ext
  · exact RingHom.ext fun t => (infinityToFiniteOpen_constant a b t).symm
  · change (↑((axisUnit (finiteEquation a b))⁻¹) : ReciprocalOpen (finiteEquation a b)) *
        algebraMap _ _ (axis (finiteEquation a b)) = infinityToFiniteOpen a b 1
    rw [map_one, ← axisUnit_value, Units.inv_mul]
  · exact (infinityToFiniteOpen_ordinate a b).symm
  · change (↑((axisUnit (finiteEquation a b))⁻¹) : ReciprocalOpen (finiteEquation a b)) *
        algebraMap (AbscissaChart (finiteEquation a b)) _ 1 =
          infinityToFiniteOpen a b (axis (infinityEquation a b))
    rw [map_one, mul_one, infinityToFiniteOpen_axis]

private theorem morphism_congr {c d : WeightedCoordinates a b S} (h : c = d)
    (hc : Ideal.span {c.x, c.z} = ⊤) (hd : Ideal.span {d.x, d.z} = ⊤) :
    c.morphism hc = d.morphism hd := by
  subst d
  rfl

private noncomputable def translateFinite (a b α : R) (root : α^3+a*α+b=0)
    (beta : IsUnit (3*α^2+a)) : Spec (CommRingCat.of (AbscissaChart (finiteEquation a b))) ⟶
      gluedCurve a b :=
  ((finiteCoordinates a b).translate α root).morphism
    ((finiteCoordinates a b).span_translate α root beta (finiteCoordinates_span a b))

private noncomputable def translateInfinity (a b α : R) (root : α^3+a*α+b=0)
    (beta : IsUnit (3*α^2+a)) : Spec (CommRingCat.of (AbscissaChart (infinityEquation a b))) ⟶
      gluedCurve a b :=
  ((infinityCoordinates a b).translate α root).morphism
    ((infinityCoordinates a b).span_translate α root beta (infinityCoordinates_span a b))

private theorem translation_overlap (a b α : R) (root : α^3+a*α+b=0)
    (beta : IsUnit (3*α^2+a)) :
    curveOverlapFinite a b ≫ translateFinite a b α root beta =
      curveOverlapInfinity a b ≫ translateInfinity a b α root beta := by
  let w := (axisUnit (finiteEquation a b))⁻¹
  let j : AbscissaChart (finiteEquation a b) →+* ReciprocalOpen (finiteEquation a b) := algebraMap _ _
  let k := infinityToFiniteOpen a b
  let f := finiteCoordinates a b
  let g := infinityCoordinates a b
  have hj := f.span_translate α root beta (finiteCoordinates_span a b)
  have hk := g.span_translate α root beta (infinityCoordinates_span a b)
  have hj' := (f.translate α root).span_map j hj
  have hk' := (g.translate α root).span_map k hk
  have h : (((f.translate α root).map j).scale w) = (g.translate α root).map k := calc
    _ = ((f.map j).translate α root).scale w := congrArg (fun d => d.scale w) (f.translate_map α root j)
    _ = ((f.map j).scale w).translate α root := ((f.map j).translate_scale α root w).symm
    _ = (g.map k).translate α root := congrArg (fun d => d.translate α root) (coordinates_overlap a b)
    _ = _ := (g.translate_map α root k).symm
  rw [curveOverlapFinite_eq_specMap, curveOverlapInfinity_eq_specMap]
  calc
    _ = ((f.translate α root).map j).morphism hj' := (f.translate α root).morphism_map hj j hj'
    _ = (((f.translate α root).map j).scale w).morphism
        (((f.translate α root).map j).span_scale w hj') :=
      (((f.translate α root).map j).morphism_scale w hj').symm
    _ = ((g.translate α root).map k).morphism hk' := morphism_congr h _ _
    _ = _ := ((g.translate α root).morphism_map hk k hk').symm

/-- Translation by `(α,0)` as a morphism on the entire two-chart curve. -/
noncomputable def twoTorsionTranslation (a b α : R) (root : α^3+a*α+b=0)
    (beta : IsUnit (3*α^2+a)) : gluedCurve a b ⟶ gluedCurve a b :=
  pushout.desc (translateFinite a b α root beta) (translateInfinity a b α root beta)
    (translation_overlap a b α root beta)

@[reassoc, simp] theorem twoTorsionTranslation_over (a b α : R) (root : α^3+a*α+b=0)
    (beta : IsUnit (3*α^2+a)) :
    twoTorsionTranslation a b α root beta ≫ gluedCurveStructure a b = gluedCurveStructure a b := by
  apply pushout.hom_ext
  · rw [twoTorsionTranslation, pushout.inl_desc_assoc, finiteChart_gluedCurveStructure, translateFinite,
      WeightedCoordinates.morphism_over]
  · rw [twoTorsionTranslation, pushout.inr_desc_assoc, infinityChart_gluedCurveStructure, translateInfinity,
      WeightedCoordinates.morphism_over]

section RationalPoints

variable {K : Type u} [Field K]

open Polynomial

private theorem finiteMorphism_point {a b : K} (c : WeightedCoordinates a b K)
    (hbase : c.base = RingHom.id K) (v : Kˣ) (hv : (v : K) = c.z)
    {x y : K} (h : y^2 = x^3+a*x+b)
    (hx : c.x * ↑v⁻¹ = x) (hy : c.y * (↑v⁻¹ : K)^2 = y) :
    c.finiteMorphism v hv = affineRationalPoint a b x y h := by
  unfold WeightedCoordinates.finiteMorphism affineRationalPoint
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply chartHom_ext
  · intro t
    simp [WeightedCoordinates.finiteHom, hbase]
  · simpa only [CommRingCat.hom_ofHom, WeightedCoordinates.finiteHom, chartHom_axis] using hx
  · simpa only [CommRingCat.hom_ofHom, WeightedCoordinates.finiteHom, chartHom_ordinate] using hy

private theorem infinityMorphism_origin {a b : K} (c : WeightedCoordinates a b K)
    (hbase : c.base = RingHom.id K) (v : Kˣ) (hv : (v : K) = c.x)
    (hy : c.y = 0) (hz : c.z = 0) :
    c.infinityMorphism v hv = originRationalPoint a b := by
  unfold WeightedCoordinates.infinityMorphism originRationalPoint
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply chartHom_ext
  · intro t
    simp [WeightedCoordinates.infinityHom, hbase]
  · simp [WeightedCoordinates.infinityHom, hz]
  · simp [WeightedCoordinates.infinityHom, hy]

theorem twoTorsionTranslation_origin (a b α : K) (root : α^3+a*α+b=0)
    (beta : IsUnit (3*α^2+a)) :
    originRationalPoint a b ≫ twoTorsionTranslation a b α root beta =
      affineRationalPoint a b α 0 (by simpa using root.symm) := by
  let f : AbscissaChart (infinityEquation a b) →+* K :=
    chartHom _ (RingHom.id K) 0 0 (by simp)
  let c := (infinityCoordinates a b).translate α root
  have hbase : (c.map f).base = RingHom.id K :=
    RingHom.ext fun _ => chartHom_constant _ _ _ _ _ _
  have hx : (c.map f).x = α := by
    change f (chartConstants _ α * (1 - chartConstants _ α * axis _) +
      chartConstants _ (3*α^2+a) * axis _) = α
    simp [f]
  have hy : (c.map f).y = 0 := by
    change f (-chartConstants _ (3*α^2+a) * ordinate _) = 0
    simp [f]
  have hz : (c.map f).z = 1 := by
    change f (1 - chartConstants _ α * axis _) = 1
    simp [f]
  rw [originRationalPoint, twoTorsionTranslation, Category.assoc, pushout.inr_desc, translateInfinity]
  exact (c.morphism_restrict_finite _ f 1 hz.symm).trans
    (finiteMorphism_point (c.map f) hbase 1 hz.symm _ (by simpa using hx) (by simpa using hy))

private noncomputable abbrev finiteEval (a b x y : K) (h : y^2 = x^3+a*x+b) :
    AbscissaChart (finiteEquation a b) →+* K :=
  chartHom _ (RingHom.id K) x y (by simpa using h)

private theorem finiteEval_translation (a b α x y : K) (root : α^3+a*α+b=0)
    (onCurve : y^2 = x^3+a*x+b) :
    let c := ((finiteCoordinates a b).translate α root).map (finiteEval a b x y onCurve)
    c.base = RingHom.id K ∧ c.x = α*(x-α)+(3*α^2+a) ∧
      c.y = -(3*α^2+a)*y ∧ c.z = x-α := by
  dsimp only
  refine ⟨RingHom.ext fun _ => chartHom_constant _ _ _ _ _ _, ?_, ?_, ?_⟩
  · change finiteEval a b x y onCurve (chartConstants _ α *
      (axis _ - chartConstants _ α*1) + chartConstants _ (3*α^2+a)*1) = _
    simp [finiteEval]
  · change finiteEval a b x y onCurve (-chartConstants _ (3*α^2+a)*ordinate _) = _
    simp [finiteEval]
  · change finiteEval a b x y onCurve (axis _ - chartConstants _ α*1) = _
    simp [finiteEval]

theorem twoTorsionTranslation_at_torsion (a b α : K) (root : α^3+a*α+b=0)
    (beta : IsUnit (3*α^2+a)) :
    affineRationalPoint a b α 0 (by simpa using root.symm) ≫
      twoTorsionTranslation a b α root beta = originRationalPoint a b := by
  let onCurve : (0 : K)^2 = α^3+a*α+b := by simpa using root.symm
  let f := finiteEval a b α 0 onCurve
  let c := (finiteCoordinates a b).translate α root
  let v := beta.unit
  obtain ⟨hb, hx, hy, hz⟩ := finiteEval_translation a b α α 0 root onCurve
  have hx' : (c.map f).x = 3*α^2+a := hx.trans (by simp)
  have hy' : (c.map f).y = 0 := hy.trans (mul_zero _)
  have hz' : (c.map f).z = 0 := hz.trans (sub_self _)
  have hv : (v : K) = (c.map f).x := beta.unit_spec.trans hx'.symm
  rw [affineRationalPoint, twoTorsionTranslation, Category.assoc, pushout.inl_desc, translateFinite]
  exact (c.morphism_restrict_infinity _ f v hv).trans
    (infinityMorphism_origin (c.map f) hb v hv hy' hz')

theorem twoTorsionTranslation_at_finite (a b α x y : K) (root : α^3+a*α+b=0)
    (beta : IsUnit (3*α^2+a)) (onCurve : y^2 = x^3+a*x+b) (hα : x ≠ α)
    (hResult : (-(3*α^2+a)*y/(x-α)^2)^2 =
      (α+(3*α^2+a)/(x-α))^3 + a*(α+(3*α^2+a)/(x-α)) + b) :
    affineRationalPoint a b x y onCurve ≫ twoTorsionTranslation a b α root beta =
      affineRationalPoint a b (α+(3*α^2+a)/(x-α)) (-(3*α^2+a)*y/(x-α)^2) hResult := by
  let f := finiteEval a b x y onCurve
  let c := (finiteCoordinates a b).translate α root
  have h : x-α ≠ 0 := sub_ne_zero.mpr hα
  let v := Units.mk0 (x-α) h
  obtain ⟨hb, hx, hy, hz⟩ := finiteEval_translation a b α x y root onCurve
  have hv : (v : K) = (c.map f).z := hz.symm
  rw [affineRationalPoint, twoTorsionTranslation, Category.assoc, pushout.inl_desc, translateFinite]
  refine (c.morphism_restrict_finite _ f v hv).trans
    (finiteMorphism_point (c.map f) hb v hv hResult ?_ ?_)
  · change (c.map f).x * (x-α)⁻¹ = _
    rw [hx, div_eq_mul_inv, add_mul, mul_assoc, mul_inv_cancel₀ h, mul_one]
  · change (c.map f).y * (x-α)⁻¹ ^ 2 = _
    rw [hy, div_eq_mul_inv, inv_pow]

private theorem short_cubic (W : WeierstrassCurve.Affine K)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    {x y : K} (h : W.Equation x y) : y^2 = x^3+W.a₄*x+W.a₆ := by
  simpa only [short₁, short₂, short₃, zero_mul, add_zero, zero_add] using
    (W.equation_iff x y).mp h

/-- The global translation associated to a nonsingular affine point of ordinate zero. -/
noncomputable def twoTorsionTranslationOfPoint (W : WeierstrassCurve.Affine K)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    (α : K) (ht : W.Nonsingular α 0) : gluedCurve W.a₄ W.a₆ ⟶ gluedCurve W.a₄ W.a₆ :=
  twoTorsionTranslation W.a₄ W.a₆ α
    (by simpa using (short_cubic W short₁ short₂ short₃ ht.1).symm)
    (isUnit_iff_ne_zero.mpr (twoTorsion_beta_ne_zero W short₁ short₂ short₃ ht))

@[reassoc, simp]
theorem twoTorsionTranslationOfPoint_over (W : WeierstrassCurve.Affine K)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    (α : K) (ht : W.Nonsingular α 0) :
    twoTorsionTranslationOfPoint W short₁ short₂ short₃ α ht ≫ gluedCurveStructure W.a₄ W.a₆ =
      gluedCurveStructure W.a₄ W.a₆ := by
  rw [twoTorsionTranslationOfPoint, twoTorsionTranslation_over]

private theorem affinePoint_congr (a b : K) {x y x' y' : K}
    (h : y^2 = x^3+a*x+b) (h' : y'^2 = x'^3+a*x'+b) (hx : x = x') (hy : y = y') :
    affineRationalPoint a b x y h = affineRationalPoint a b x' y' h' := by
  subst x'
  subst y'
  rfl

/-- On rational points the scheme translation agrees with elliptic-curve addition. -/
theorem twoTorsionTranslationOfPoint_apply (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    [DecidableEq K] (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    (α : K) (ht : W.Nonsingular α 0) (P : W.Point) :
    ((weierstrassRationalPointEquiv W short₁ short₂ short₃) P).1 ≫
      twoTorsionTranslationOfPoint W short₁ short₂ short₃ α ht =
    ((weierstrassRationalPointEquiv W short₁ short₂ short₃)
      (P + WeierstrassCurve.Affine.Point.some α 0 ht)).1 := by
  let a := W.a₄
  let b := W.a₆
  have root : α^3+a*α+b=0 := by simpa using (short_cubic W short₁ short₂ short₃ ht.1).symm
  have beta : IsUnit (3*α^2+a) :=
    isUnit_iff_ne_zero.mpr (twoTorsion_beta_ne_zero W short₁ short₂ short₃ ht)
  cases P with
  | zero =>
    change ((weierstrassRationalPointEquiv W short₁ short₂ short₃) 0).1 ≫ _ = _
    rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, weierstrassRationalPointEquiv_zero,
      weierstrassRationalPointEquiv_some,
      twoTorsionTranslationOfPoint]
    exact twoTorsionTranslation_origin a b α root beta
  | some x y hp =>
    by_cases hα : x = α
    · subst x
      have ey : y^2 = 0 := (short_cubic W short₁ short₂ short₃ hp.1).trans root
      have ey' : y = 0 := eq_zero_of_pow_eq_zero ey
      subst y
      have hn : (0 : K) = W.negY α 0 := by simp [WeierstrassCurve.Affine.negY, short₁, short₃]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hn,
        weierstrassRationalPointEquiv_some, weierstrassRationalPointEquiv_zero, twoTorsionTranslationOfPoint]
      exact twoTorsionTranslation_at_torsion a b α root beta
    · let l := W.slope x α y 0
      have hxy := addTwoTorsion_coordinates W short₁ short₂ short₃ ht.1 hp.1 hα
      have hx : W.addX x α l = α+(3*α^2+a)/(x-α) := hxy.1
      have hy : W.addY x α y l = -(3*α^2+a)*y/(x-α)^2 := by
        simpa only [neg_mul] using hxy.2
      have hAdd := W.nonsingular_add hp ht
        (fun h => hα h.1)
      have heq := short_cubic W short₁ short₂ short₃ hAdd.1
      have hOut : (-(3*α^2+a)*y/(x-α)^2)^2 =
          (α+(3*α^2+a)/(x-α))^3 + a*(α+(3*α^2+a)/(x-α)) + b := by
        change (W.addY x α y l)^2 = (W.addX x α l)^3 + a*W.addX x α l + b at heq
        simpa only [hx, hy] using heq
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hα, weierstrassRationalPointEquiv_some,
        weierstrassRationalPointEquiv_some, twoTorsionTranslationOfPoint]
      exact (twoTorsionTranslation_at_finite a b α x y root beta
        (short_cubic W short₁ short₂ short₃ hp.1) hα hOut).trans
          (affinePoint_congr a b _ _ hx.symm hy.symm)

end RationalPoints

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.twoTorsionTranslation
#print axioms SemaevGeometry.Abscissa.twoTorsionTranslation_over

#print axioms SemaevGeometry.Abscissa.twoTorsionTranslationOfPoint_apply
