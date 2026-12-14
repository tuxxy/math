module

public import SemaevAbscissa
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.Tactic.Ring
import SemaevTwoTorsionTranslation

/-!
# Weighted coordinates on the two-chart Weierstrass curve

A triple of weights `(1,2,1)` with no common zero on its outer coordinates
defines a morphism to the glued curve. This construction is used to turn
the two-torsion translations into global morphisms.
-/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {a b : R}

/-- Coordinates for the finite and reciprocal presentations of the curve. -/
@[ext] structure WeightedCoordinates (a b : R) (S : Type u) [CommRing S] where
  base : R →+* S
  x : S
  y : S
  z : S
  equation : y^2 = z * (x^3 + base a*x*z^2 + base b*z^3)

namespace WeightedCoordinates

variable (c : WeightedCoordinates a b S)

/-- Pull back the three coordinates along a homomorphism. -/
abbrev map (f : S →+* T) : WeightedCoordinates a b T where
  base := f.comp c.base
  x := f c.x
  y := f c.y
  z := f c.z
  equation := by
    simpa only [map_add, map_mul, map_pow, RingHom.comp_apply] using congrArg f c.equation

@[expose] noncomputable def finiteHom (u : Sˣ) (h : (u : S) = c.z) :
    AbscissaChart (finiteEquation a b) →+* S :=
  chartHom _ c.base (c.x * ↑u⁻¹) (c.y * (↑u⁻¹ : S)^2) (by
    rw [finiteEquation_eval₂]
    have heq := c.equation
    rw [← h] at heq
    simpa using twoTorsion_finite_chart (c.base a) (c.base b) 1 c.x (-c.y) u
      (by simpa using heq))

@[expose] noncomputable def infinityHom (u : Sˣ) (h : (u : S) = c.x) :
    AbscissaChart (infinityEquation a b) →+* S :=
  chartHom _ c.base (c.z * ↑u⁻¹) (c.y * (↑u⁻¹ : S)^2) (by
    rw [infinityEquation_eval₂]
    have heq := c.equation
    rw [← h] at heq
    simpa using twoTorsion_reciprocal_chart (c.base a) (c.base b) 1 c.z (-c.y) u
      (by simpa using heq))

private theorem finiteHom_map (f : S →+* T) (u : Sˣ) (hu : (u : S) = c.z) :
    f.comp (c.finiteHom u hu) =
      (c.map f).finiteHom (Units.map f.toMonoidHom u) (congrArg f hu) := by
  apply chartHom_ext <;> simp [finiteHom]

private theorem infinityHom_map (f : S →+* T) (u : Sˣ) (hu : (u : S) = c.x) :
    f.comp (c.infinityHom u hu) =
      (c.map f).infinityHom (Units.map f.toMonoidHom u) (congrArg f hu) := by
  apply chartHom_ext <;> simp [infinityHom]

/-- Where the last coordinate is a unit, use the finite chart. -/
@[expose] noncomputable def finiteMorphism (u : Sˣ) (hu : (u : S) = c.z) :
    Spec (CommRingCat.of S) ⟶ gluedCurve a b :=
  Spec.map (CommRingCat.ofHom (c.finiteHom u hu)) ≫
    pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b)

/-- Where the first coordinate is a unit, use the reciprocal chart. -/
@[expose] noncomputable def infinityMorphism (u : Sˣ) (hu : (u : S) = c.x) :
    Spec (CommRingCat.of S) ⟶ gluedCurve a b :=
  Spec.map (CommRingCat.ofHom (c.infinityHom u hu)) ≫
    pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b)

@[reassoc]
theorem finiteMorphism_map (f : S →+* T) (u : Sˣ) (hu : (u : S) = c.z) :
    Spec.map (CommRingCat.ofHom f) ≫ c.finiteMorphism u hu =
      (c.map f).finiteMorphism (Units.map f.toMonoidHom u) (congrArg f hu) := by
  rw [finiteMorphism, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, finiteHom_map]
  rfl

@[reassoc]
theorem infinityMorphism_map (f : S →+* T) (u : Sˣ) (hu : (u : S) = c.x) :
    Spec.map (CommRingCat.ofHom f) ≫ c.infinityMorphism u hu =
      (c.map f).infinityMorphism (Units.map f.toMonoidHom u) (congrArg f hu) := by
  rw [infinityMorphism, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, infinityHom_map]
  rfl

/-- The two normalized morphisms agree where both outer coordinates are units. -/
theorem finiteMorphism_eq_infinityMorphism (u v : Sˣ) (hu : (u : S) = c.z)
    (hv : (v : S) = c.x) : c.finiteMorphism u hu = c.infinityMorphism v hv := by
  let p := finiteEquation a b
  let f := c.finiteHom u hu
  let w := v * u⁻¹
  have hAxis : f (axis p) = (w : S) := by
    change c.finiteHom u hu (axis (finiteEquation a b)) = _
    simp [finiteHom, w, hv]
  let L : ReciprocalOpen p →+* S :=
    IsLocalization.Away.lift (axis p) (hAxis.symm ▸ w.isUnit)
  have hL (x : AbscissaChart p) : L (algebraMap _ _ x) = f x :=
    IsLocalization.Away.lift_eq (axis p) _ x
  have hUnit : Units.map L.toMonoidHom (axisUnit p) = w := by
    apply Units.ext
    change L ↑(axisUnit p) = ↑w
    rw [axisUnit_value, hL, hAxis]
  have hInv : L (↑((axisUnit p)⁻¹) : ReciprocalOpen p) = (u : S) * ↑v⁻¹ := by
    have h := congrArg (fun q : Sˣ => (↑(q⁻¹) : S)) hUnit
    simpa [w] using h
  have hRecip : L.comp (infinityToFiniteOpen a b) = c.infinityHom v hv := by
    apply chartHom_ext
    · intro r
      change L (infinityToFiniteOpen a b (chartConstants (infinityEquation a b) r)) = _
      rw [infinityToFiniteOpen_constant, hL]
      simp only [f, finiteHom, infinityHom, chartHom_constant]
    · change L (infinityToFiniteOpen a b (axis (infinityEquation a b))) = _
      rw [infinityToFiniteOpen_axis, hInv, hu]
      simp only [infinityHom, chartHom_axis]
    · change L (infinityToFiniteOpen a b (ordinate (infinityEquation a b))) = _
      rw [infinityToFiniteOpen_ordinate, map_mul, map_pow, hInv, hL]
      simp only [f, finiteHom, infinityHom, chartHom_ordinate]
      calc
        _ = c.y * ((u : S) * ↑u⁻¹)^2 * (↑v⁻¹ : S)^2 := by ring
        _ = _ := by simp
  have finiteFactor : Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom L) ≫ curveOverlapFinite a b := by
    rw [curveOverlapFinite_eq_specMap, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => (hL x).symm)
  have infinityFactor : Spec.map (CommRingCat.ofHom (c.infinityHom v hv)) =
      Spec.map (CommRingCat.ofHom L) ≫ curveOverlapInfinity a b := by
    rw [curveOverlapInfinity_eq_specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hRecip]
  rw [finiteMorphism, infinityMorphism, show c.finiteHom u hu = f from rfl,
    finiteFactor, infinityFactor, Category.assoc, Category.assoc, pushout.condition]


@[simp] private theorem map_map (f : S →+* T) {U : Type u} [CommRing U]
    (g : T →+* U) : (c.map f).map g = c.map (g.comp f) := rfl

private theorem finiteMorphism_congr {c' : WeightedCoordinates a b S}
    (e : c = c') {v v' : Sˣ} (ev : v = v') (hv : (v : S) = c.z) (hv' : (v' : S) = c'.z) :
    c.finiteMorphism v hv = c'.finiteMorphism v' hv' := by
  subst c'
  subst v'
  rfl

private theorem infinityMorphism_congr {c' : WeightedCoordinates a b S}
    (e : c = c') {v v' : Sˣ} (ev : v = v') (hv : (v : S) = c.x) (hv' : (v' : S) = c'.x) :
    c.infinityMorphism v hv = c'.infinityMorphism v' hv' := by
  subst c'
  subst v'
  rfl

private noncomputable abbrev inclusion (w : S) :
    Spec (CommRingCat.of (Localization.Away w)) ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away w)))

private noncomputable def localUnit (w : S) : (Localization.Away w)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away w) w).unit

private theorem localUnit_val (w : S) : (localUnit w : Localization.Away w) =
    algebraMap S (Localization.Away w) w :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away w) w).unit_spec

private noncomputable def onFinite :
    Spec (CommRingCat.of (Localization.Away c.z)) ⟶ gluedCurve a b :=
  (c.map (algebraMap S (Localization.Away c.z))).finiteMorphism (localUnit c.z) (localUnit_val c.z)

private noncomputable def onInfinity :
    Spec (CommRingCat.of (Localization.Away c.x)) ⟶ gluedCurve a b :=
  (c.map (algebraMap S (Localization.Away c.x))).infinityMorphism (localUnit c.x) (localUnit_val c.x)

set_option backward.isDefEq.respectTransparency false in
private theorem overlap_agree :
    pullback.fst (inclusion c.z) (inclusion c.x) ≫ c.onFinite =
      pullback.snd (inclusion c.z) (inclusion c.x) ≫ c.onInfinity := by
  let l := inclusion c.z
  let r := inclusion c.x
  let P := pullback l r
  let e := P.isoSpec
  let f := (Spec.preimage (e.inv ≫ pullback.fst l r)).hom
  let g := (Spec.preimage (e.inv ≫ pullback.snd l r)).hom
  have hf : Spec.map (CommRingCat.ofHom f) = e.inv ≫ pullback.fst l r :=
    Spec.map_preimage _
  have hg : Spec.map (CommRingCat.ofHom g) = e.inv ≫ pullback.snd l r :=
    Spec.map_preimage _
  have h : f.comp (algebraMap S (Localization.Away c.z)) =
      g.comp (algebraMap S (Localization.Away c.x)) := by
    have he : CommRingCat.ofHom (f.comp (algebraMap S (Localization.Away c.z))) =
        CommRingCat.ofHom (g.comp (algebraMap S (Localization.Away c.x))) := by
      apply Spec.map_injective
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, hf, hg,
        Category.assoc, Category.assoc, pullback.condition]
    exact congrArg CommRingCat.Hom.hom he
  have hc : (c.map (algebraMap S (Localization.Away c.z))).map f =
      (c.map (algebraMap S (Localization.Away c.x))).map g := by
    simp only [map_map, h]
  have hz : (↑(Units.map f.toMonoidHom (localUnit c.z)) : Γ(P, ⊤)) =
      ((c.map (algebraMap S (Localization.Away c.x))).map g).z :=
    (congrArg f (localUnit_val c.z)).trans (congrArg WeightedCoordinates.z hc)
  change pullback.fst l r ≫ c.onFinite = pullback.snd l r ≫ c.onInfinity
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc, ← Category.assoc, ← hf, ← hg, onFinite, onInfinity,
    finiteMorphism_map, infinityMorphism_map]
  exact (finiteMorphism_congr _ hc rfl _ hz).trans
    (finiteMorphism_eq_infinityMorphism _ _ _ hz _)

private def openCoordinate (i : Bool) : S := if i then c.x else c.z

private theorem range_openCoordinate : Set.range c.openCoordinate = {c.x, c.z} := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    cases i <;> simp [openCoordinate]
  · intro hw
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hw :
        w = c.x ∨ w = c.z) with h | h
    · exact ⟨true, by simp [openCoordinate, h]⟩
    · exact ⟨false, by simp [openCoordinate, h]⟩

private noncomputable def affineCover (span : Ideal.span {c.x, c.z} = ⊤) :
    (Spec (CommRingCat.of S)).OpenCover :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of S) c.openCoordinate
    (by rw [range_openCoordinate, span])).openCover

private noncomputable def localMap (span : Ideal.span {c.x, c.z} = ⊤) :
    ∀ i : (c.affineCover span).I₀, (c.affineCover span).X i ⟶ gluedCurve a b
  | false => c.onFinite
  | true => c.onInfinity

private theorem localMap_compatible (span : Ideal.span {c.x, c.z} = ⊤)
    (i j : (c.affineCover span).I₀) :
    pullback.fst ((c.affineCover span).f i) ((c.affineCover span).f j) ≫ c.localMap span i =
      pullback.snd ((c.affineCover span).f i) ((c.affineCover span).f j) ≫ c.localMap span j := by
  have same (i : (c.affineCover span).I₀) :
      pullback.fst ((c.affineCover span).f i) ((c.affineCover span).f i) =
        pullback.snd ((c.affineCover span).f i) ((c.affineCover span).f i) :=
    (cancel_mono ((c.affineCover span).f i)).mp pullback.condition
  change Bool at i j
  cases i <;> cases j
  · rw [same false]
  · exact c.overlap_agree
  · change pullback.fst (inclusion c.x) (inclusion c.z) ≫ c.onInfinity =
      pullback.snd (inclusion c.x) (inclusion c.z) ≫ c.onFinite
    have h := congrArg (fun g => (pullbackSymmetry (inclusion c.x) (inclusion c.z)).hom ≫ g)
      c.overlap_agree
    simpa only [← Category.assoc, pullbackSymmetry_hom_comp_fst,
      pullbackSymmetry_hom_comp_snd] using h.symm
  · rw [same true]

/-- A weighted triple with outer coordinates generating the unit ideal defines a scheme map. -/
noncomputable def morphism (span : Ideal.span {c.x, c.z} = ⊤) :
    Spec (CommRingCat.of S) ⟶ gluedCurve a b :=
  (c.affineCover span).glueMorphisms (c.localMap span) (c.localMap_compatible span)

@[reassoc, simp] private theorem inclusion_z_morphism (span : Ideal.span {c.x, c.z} = ⊤) :
    inclusion c.z ≫ c.morphism span = c.onFinite :=
  (c.affineCover span).ι_glueMorphisms _ _ false

@[reassoc, simp] private theorem inclusion_x_morphism (span : Ideal.span {c.x, c.z} = ⊤) :
    inclusion c.x ≫ c.morphism span = c.onInfinity :=
  (c.affineCover span).ι_glueMorphisms _ _ true

private noncomputable def localizationLift (f : S →+* T) (w : S) (u : Tˣ)
    (hu : (u : T) = f w) : Localization.Away w →+* T :=
  IsLocalization.Away.lift w (hu ▸ u.isUnit)

private theorem localizationLift_comp (f : S →+* T) (w : S) (u : Tˣ)
    (hu : (u : T) = f w) : (localizationLift f w u hu).comp (algebraMap S _) = f :=
  IsLocalization.Away.lift_comp w _

private theorem localizationLift_unit (f : S →+* T) (w : S) (u : Tˣ)
    (hu : (u : T) = f w) : Units.map (localizationLift f w u hu).toMonoidHom (localUnit w) = u := by
  apply Units.ext
  change localizationLift f w u hu (localUnit w : Localization.Away w) = (u : T)
  rw [localUnit_val, ← RingHom.comp_apply, localizationLift_comp, hu]

private theorem specMap_factor (f : S →+* T) (w : S) (u : Tˣ) (hu : (u : T) = f w) :
    Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (localizationLift f w u hu)) ≫ inclusion w := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, localizationLift_comp]

/-- The glued map uses the finite formula wherever the last coordinate is a unit. -/
@[reassoc] theorem morphism_restrict_finite (span : Ideal.span {c.x, c.z} = ⊤)
    (f : S →+* T) (u : Tˣ) (hu : (u : T) = f c.z) :
    Spec.map (CommRingCat.ofHom f) ≫ c.morphism span = (c.map f).finiteMorphism u hu := by
  let g := localizationLift f c.z u hu
  have hCoords : (c.map (algebraMap S (Localization.Away c.z))).map g = c.map f := by
    rw [map_map, show g.comp (algebraMap S _) = f from localizationLift_comp f c.z u hu]
  calc
    _ = Spec.map (CommRingCat.ofHom g) ≫ c.onFinite := by
      rw [← inclusion_z_morphism c span, ← Category.assoc, ← specMap_factor]
    _ = _ := (finiteMorphism_map (c.map (algebraMap S (Localization.Away c.z))) g
      (localUnit c.z) (localUnit_val c.z)).trans
        (finiteMorphism_congr _ hCoords (localizationLift_unit f c.z u hu) _ hu)

/-- The glued map uses the reciprocal formula wherever the first coordinate is a unit. -/
@[reassoc] theorem morphism_restrict_infinity (span : Ideal.span {c.x, c.z} = ⊤)
    (f : S →+* T) (u : Tˣ) (hu : (u : T) = f c.x) :
    Spec.map (CommRingCat.ofHom f) ≫ c.morphism span = (c.map f).infinityMorphism u hu := by
  let g := localizationLift f c.x u hu
  have hCoords : (c.map (algebraMap S (Localization.Away c.x))).map g = c.map f := by
    rw [map_map, show g.comp (algebraMap S _) = f from localizationLift_comp f c.x u hu]
  calc
    _ = Spec.map (CommRingCat.ofHom g) ≫ c.onInfinity := by
      rw [← inclusion_x_morphism c span, ← Category.assoc, ← specMap_factor]
    _ = _ := (infinityMorphism_map (c.map (algebraMap S (Localization.Away c.x))) g
      (localUnit c.x) (localUnit_val c.x)).trans
        (infinityMorphism_congr _ hCoords (localizationLift_unit f c.x u hu) _ hu)

/-- Forming the glued map commutes with pulling back the weighted coordinates. -/
@[reassoc] theorem morphism_map (span : Ideal.span {c.x, c.z} = ⊤) (f : S →+* T)
    (span' : Ideal.span {(c.map f).x, (c.map f).z} = ⊤) :
    Spec.map (CommRingCat.ofHom f) ≫ c.morphism span = (c.map f).morphism span' := by
  apply ((c.map f).affineCover span').hom_ext
  intro i
  change Bool at i
  cases i
  · change inclusion (f c.z) ≫ Spec.map (CommRingCat.ofHom f) ≫ c.morphism span =
        inclusion (f c.z) ≫ (c.map f).morphism span'
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (morphism_restrict_finite c span _ (localUnit (f c.z)) (localUnit_val (f c.z))).trans
      (inclusion_z_morphism (c.map f) span').symm
  · change inclusion (f c.x) ≫ Spec.map (CommRingCat.ofHom f) ≫ c.morphism span =
        inclusion (f c.x) ≫ (c.map f).morphism span'
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (morphism_restrict_infinity c span _ (localUnit (f c.x)) (localUnit_val (f c.x))).trans
      (inclusion_x_morphism (c.map f) span').symm

/-- Rescale a triple by its coordinate weights. -/
abbrev scale (w : Sˣ) : WeightedCoordinates a b S where
  base := c.base
  x := (w : S)*c.x
  y := (w : S)^2*c.y
  z := (w : S)*c.z
  equation := by
    calc
      _ = (w : S)^4*c.y^2 := by ring
      _ = _ := by rw [c.equation]; ring

private theorem map_scale (f : S →+* T) (w : Sˣ) :
    (c.scale w).map f = (c.map f).scale (Units.map f.toMonoidHom w) := by
  refine WeightedCoordinates.ext rfl (map_mul _ _ _) ?_ (map_mul _ _ _)
  change f ((w : S)^2 * c.y) = (f w)^2 * f c.y
  rw [map_mul, map_pow]

private theorem normalize_scale (w v : Sˣ) (t : S) (i : ℕ) :
    (w : S)^i*t*(↑((w*v)⁻¹) : S)^i = t*(↑v⁻¹ : S)^i := by
  rw [mul_inv_rev, Units.val_mul, mul_pow]
  calc
    _ = t*((w : S)^i*(↑w⁻¹ : S)^i)*(↑v⁻¹ : S)^i := by ring
    _ = _ := by rw [← mul_pow, Units.mul_inv, one_pow, mul_one]

private theorem finiteMorphism_scale (w v : Sˣ) (hv : (v : S) = c.z)
    (hv' : (↑(w*v) : S) = (c.scale w).z) :
    (c.scale w).finiteMorphism (w*v) hv' = c.finiteMorphism v hv := by
  have h : (c.scale w).finiteHom (w*v) hv' = c.finiteHom v hv := by
    apply chartHom_ext
    · intro t
      simp only [finiteHom, chartHom_constant]
    · simp only [finiteHom, chartHom_axis]
      simpa only [pow_one] using normalize_scale w v c.x 1
    · simp only [finiteHom, chartHom_ordinate]
      exact normalize_scale w v c.y 2
  simp only [finiteMorphism, h]

private theorem infinityMorphism_scale (w v : Sˣ) (hv : (v : S) = c.x)
    (hv' : (↑(w*v) : S) = (c.scale w).x) :
    (c.scale w).infinityMorphism (w*v) hv' = c.infinityMorphism v hv := by
  have h : (c.scale w).infinityHom (w*v) hv' = c.infinityHom v hv := by
    apply chartHom_ext
    · intro t
      simp only [infinityHom, chartHom_constant]
    · simp only [infinityHom, chartHom_axis]
      simpa only [pow_one] using normalize_scale w v c.z 1
    · simp only [infinityHom, chartHom_ordinate]
      exact normalize_scale w v c.y 2
  simp only [infinityMorphism, h]

theorem span_scale (w : Sˣ) (span : Ideal.span {c.x, c.z} = ⊤) :
    Ideal.span {(c.scale w).x, (c.scale w).z} = ⊤ := by
  change Ideal.span {(w : S)*c.x, (w : S)*c.z} = ⊤
  rw [Ideal.span_insert, Ideal.span_singleton_mul_left_unit w.isUnit,
    Ideal.span_singleton_mul_left_unit w.isUnit, ← Ideal.span_insert, span]

/-- Unit rescaling gives the same morphism on the glued curve. -/
theorem morphism_scale (w : Sˣ) (span : Ideal.span {c.x, c.z} = ⊤) :
    (c.scale w).morphism (c.span_scale w span) = c.morphism span := by
  apply (c.affineCover span).hom_ext
  intro i
  change Bool at i
  cases i
  · let j := algebraMap S (Localization.Away c.z)
    let ww := Units.map j.toMonoidHom w
    let v := localUnit c.z
    have hv : (v : Localization.Away c.z) = (c.map j).z := localUnit_val c.z
    have hv' : (↑(ww*v) : Localization.Away c.z) = j (c.scale w).z := by
      change j w * (v : Localization.Away c.z) = j ((w : S)*c.z)
      rw [hv, map_mul]
    change Spec.map (CommRingCat.ofHom j) ≫ (c.scale w).morphism _ = inclusion c.z ≫ c.morphism span
    rw [inclusion_z_morphism]
    calc
      _ = ((c.scale w).map j).finiteMorphism (ww*v) hv' :=
        (c.scale w).morphism_restrict_finite _ j (ww*v) hv'
      _ = ((c.map j).scale ww).finiteMorphism (ww*v) (by rw [Units.val_mul, hv]) :=
        finiteMorphism_congr _ (map_scale c j w) rfl _ _
      _ = _ := finiteMorphism_scale (c.map j) ww v hv _
  · let j := algebraMap S (Localization.Away c.x)
    let ww := Units.map j.toMonoidHom w
    let v := localUnit c.x
    have hv : (v : Localization.Away c.x) = (c.map j).x := localUnit_val c.x
    have hv' : (↑(ww*v) : Localization.Away c.x) = j (c.scale w).x := by
      change j w * (v : Localization.Away c.x) = j ((w : S)*c.x)
      rw [hv, map_mul]
    change Spec.map (CommRingCat.ofHom j) ≫ (c.scale w).morphism _ = inclusion c.x ≫ c.morphism span
    rw [inclusion_x_morphism]
    calc
      _ = ((c.scale w).map j).infinityMorphism (ww*v) hv' :=
        (c.scale w).morphism_restrict_infinity _ j (ww*v) hv'
      _ = ((c.map j).scale ww).infinityMorphism (ww*v) (by rw [Units.val_mul, hv]) :=
        infinityMorphism_congr _ (map_scale c j w) rfl _ _
      _ = _ := infinityMorphism_scale (c.map j) ww v hv _

theorem span_map (f : S →+* T) (span : Ideal.span {c.x, c.z} = ⊤) :
    Ideal.span {(c.map f).x, (c.map f).z} = ⊤ := by
  simpa only [Ideal.map_span, Set.image_pair, Ideal.map_top] using congrArg (Ideal.map f) span

private theorem finiteMorphism_over (v : Sˣ) (hv : (v : S) = c.z) :
    c.finiteMorphism v hv ≫ gluedCurveStructure a b = Spec.map (CommRingCat.ofHom c.base) := by
  rw [finiteMorphism, Category.assoc, finiteChart_gluedCurveStructure, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun t => by simp [finiteHom])

private theorem infinityMorphism_over (v : Sˣ) (hv : (v : S) = c.x) :
    c.infinityMorphism v hv ≫ gluedCurveStructure a b = Spec.map (CommRingCat.ofHom c.base) := by
  rw [infinityMorphism, Category.assoc, infinityChart_gluedCurveStructure, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun t => by simp [infinityHom])

@[reassoc] theorem morphism_over (span : Ideal.span {c.x, c.z} = ⊤) :
    c.morphism span ≫ gluedCurveStructure a b = Spec.map (CommRingCat.ofHom c.base) := by
  apply (c.affineCover span).hom_ext
  intro i
  change Bool at i
  cases i
  · change inclusion c.z ≫ c.morphism span ≫ gluedCurveStructure a b =
      inclusion c.z ≫ Spec.map (CommRingCat.ofHom c.base)
    rw [← Category.assoc, inclusion_z_morphism, onFinite, finiteMorphism_over, ← Spec.map_comp]
    rfl
  · change inclusion c.x ≫ c.morphism span ≫ gluedCurveStructure a b =
      inclusion c.x ≫ Spec.map (CommRingCat.ofHom c.base)
    rw [← Category.assoc, inclusion_x_morphism, onInfinity, infinityMorphism_over, ← Spec.map_comp]
    rfl

end WeightedCoordinates

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.WeightedCoordinates.morphism
#print axioms SemaevGeometry.Abscissa.WeightedCoordinates.morphism_map
#print axioms SemaevGeometry.Abscissa.WeightedCoordinates.morphism_scale
#print axioms SemaevGeometry.Abscissa.WeightedCoordinates.morphism_over
