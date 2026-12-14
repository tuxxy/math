module

public import SemaevAbscissa
public import Mathlib.Tactic.LinearCombination

/-!
# Affine addition with distinct abscissae

The usual secant formula defines a morphism on the open of the product where
both inputs lie on the finite chart and their abscissae differ.
-/

public section

namespace SemaevGeometry.Abscissa

section Secant

variable {S : Type*} [CommRing S]

def secantSlope (y₁ y₂ : S) (d : Sˣ) : S := (y₁-y₂) * ↑(d⁻¹)

def secantX (x₁ x₂ l : S) : S := l^2-x₁-x₂

def secantY (x₁ y₁ x₃ l : S) : S := l*(x₁-x₃)-y₁

theorem secant_on_cubic (a b x₁ y₁ x₂ y₂ : S) (d : Sˣ)
    (hd : (d : S) = x₁-x₂)
    (h₁ : y₁^2 = x₁^3+a*x₁+b) (h₂ : y₂^2 = x₂^3+a*x₂+b) :
    let l := secantSlope y₁ y₂ d
    let x₃ := secantX x₁ x₂ l
    let y₃ := secantY x₁ y₁ x₃ l
    y₃^2 = x₃^3+a*x₃+b := by
  let l := secantSlope y₁ y₂ d
  let x₃ := secantX x₁ x₂ l
  have hl : l * (x₁-x₂) = y₁-y₂ := by
    rw [← hd]
    simp [l, secantSlope, mul_assoc]
  have hprod : (x₁-x₂)*(l*(y₁+y₂)) = (x₁-x₂)*(x₁^2+x₁*x₂+x₂^2+a) := by
    linear_combination (y₁+y₂) * hl + h₁ - h₂
  rw [← hd] at hprod
  have hsum : l*(y₁+y₂) = x₁^2+x₁*x₂+x₂^2+a := by
    simpa [← mul_assoc] using congrArg (fun z => (↑(d⁻¹) : S)*z) hprod
  have hcoef : 2*l*y₁ = l^2*(x₁-x₂)+x₁^2+x₁*x₂+x₂^2+a := by
    linear_combination hsum - l * hl
  change (l*(x₁-x₃)-y₁)^2 = x₃^3+a*x₃+b
  dsimp only [x₃, secantX]
  linear_combination h₁ + (l^2-x₁-x₂-x₁)*hcoef

end Secant

open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

variable {R : Type u} [CommRing R]

abbrev FiniteChartRing (a b : R) := AbscissaChart (finiteEquation a b)

abbrev FiniteChartProductRing (a b : R) := FiniteChartRing a b ⊗[R] FiniteChartRing a b

private noncomputable abbrev firstTensor (a b : R) : FiniteChartRing a b →+* FiniteChartProductRing a b :=
  Algebra.TensorProduct.includeLeftRingHom

private noncomputable abbrev secondTensor (a b : R) : FiniteChartRing a b →+* FiniteChartProductRing a b :=
  Algebra.TensorProduct.includeRight.toRingHom

/-- The left abscissa minus the right abscissa in the finite chart product. -/
noncomputable def abscissaDifference (a b : R) : FiniteChartProductRing a b :=
  firstTensor a b (axis (finiteEquation a b)) - secondTensor a b (axis (finiteEquation a b))

abbrev AffineAdditionRing (a b : R) := Localization.Away (abscissaDifference a b)

private noncomputable abbrev loc (a b : R) :
    FiniteChartProductRing a b →+* AffineAdditionRing a b := algebraMap _ _

-- The first and second coordinate maps into the localization.
noncomputable def localFirst (a b : R) : FiniteChartRing a b →+* AffineAdditionRing a b :=
  (loc a b).comp (firstTensor a b)

noncomputable def localSecond (a b : R) : FiniteChartRing a b →+* AffineAdditionRing a b :=
  (loc a b).comp (secondTensor a b)

private noncomputable def localBase (a b : R) : R →+* AffineAdditionRing a b :=
  (localFirst a b).comp (chartConstants (finiteEquation a b))

private theorem localBase_second (a b c : R) :
    localBase a b c = localSecond a b (chartConstants (finiteEquation a b) c) := by
  simp only [localBase, localFirst, localSecond, RingHom.comp_apply, chartConstants_eq_algebraMap]
  congr 1
  let f : FiniteChartRing a b →ₐ[R] FiniteChartProductRing a b := Algebra.TensorProduct.includeLeft
  let g : FiniteChartRing a b →ₐ[R] FiniteChartProductRing a b := Algebra.TensorProduct.includeRight
  change f (algebraMap R (FiniteChartRing a b) c) = g (algebraMap R (FiniteChartRing a b) c)
  exact (f.commutes c).trans (g.commutes c).symm

private noncomputable def differenceUnit (a b : R) : (AffineAdditionRing a b)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := AffineAdditionRing a b) (abscissaDifference a b)).unit

private theorem differenceUnit_val (a b : R) :
    (differenceUnit a b : AffineAdditionRing a b) =
      localFirst a b (axis (finiteEquation a b)) - localSecond a b (axis (finiteEquation a b)) := by
  rw [differenceUnit, IsUnit.unit_spec]
  simp [abscissaDifference, localFirst, localSecond]

private theorem finite_chart_equation_map {T : Type u} [CommRing T]
    (a b : R) (j : FiniteChartRing a b →+* T) :
    (j (ordinate (finiteEquation a b)))^2 =
      (j (axis (finiteEquation a b)))^3 +
      j (chartConstants (finiteEquation a b) a) * j (axis (finiteEquation a b)) +
      j (chartConstants (finiteEquation a b) b) := by
  rw [← map_pow, ordinate_square_finite]
  simp only [map_add, map_mul, map_pow]

/-- The ring map of the secant formula on the distinct-abscissa open. -/
noncomputable def affineAdditionRingHom (a b : R) : FiniteChartRing a b →+* AffineAdditionRing a b := by
  let rhs := finiteEquation a b
  let x₁ := localFirst a b (axis rhs)
  let y₁ := localFirst a b (ordinate rhs)
  let x₂ := localSecond a b (axis rhs)
  let y₂ := localSecond a b (ordinate rhs)
  let l := secantSlope y₁ y₂ (differenceUnit a b)
  let x₃ := secantX x₁ x₂ l
  let y₃ := secantY x₁ y₁ x₃ l
  exact chartHom rhs (localBase a b) x₃ y₃ (by
    rw [finiteEquation_eval₂]
    exact secant_on_cubic _ _ _ _ _ _ _ (differenceUnit_val a b)
      (finite_chart_equation_map a b (localFirst a b))
      (by
        rw [localBase_second a b a, localBase_second a b b]
        exact finite_chart_equation_map a b (localSecond a b)))

private theorem affineAdditionRingHom_constant (a b c : R) :
    affineAdditionRingHom a b (chartConstants (finiteEquation a b) c) = localBase a b c := by
  rw [affineAdditionRingHom]
  simp

/-- The inclusion of the finite chart of the glued curve. -/
noncomputable abbrev finiteChartInclusion (a b : R) :
    Spec (CommRingCat.of (FiniteChartRing a b)) ⟶ gluedCurve a b :=
  pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b)

private theorem finiteChartInclusion_over (a b : R) :
    Spec.map (CommRingCat.ofHom (algebraMap R (FiniteChartRing a b))) =
      finiteChartInclusion a b ≫ gluedCurveStructure a b := by
  rw [finiteChart_gluedCurveStructure, chartConstants_eq_algebraMap]

private noncomputable abbrev finiteChartStructure (a b : R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FiniteChartRing a b)))

noncomputable abbrev CurveSquare (a b : R) := pullback (gluedCurveStructure a b) (gluedCurveStructure a b)

private noncomputable def finiteChartProductInclusion (a b : R) :
    pullback (finiteChartStructure a b) (finiteChartStructure a b) ⟶ CurveSquare a b :=
  pullback.map _ _ _ _ (finiteChartInclusion a b) (finiteChartInclusion a b) (𝟙 _)
    ((Category.comp_id _).trans (finiteChartInclusion_over a b))
    ((Category.comp_id _).trans (finiteChartInclusion_over a b))

private instance (a b : R) : IsOpenImmersion (finiteChartProductInclusion a b) :=
  MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance
    (finiteChartInclusion_over a b) (finiteChartInclusion_over a b)

/-- The distinct-abscissa open immersed in the product of the glued curves. -/
noncomputable def affineAdditionInclusion (a b : R) :
    Spec (CommRingCat.of (AffineAdditionRing a b)) ⟶ CurveSquare a b :=
  Spec.map (CommRingCat.ofHom (loc a b)) ≫
    (pullbackSpecIso R (FiniteChartRing a b) (FiniteChartRing a b)).inv ≫ finiteChartProductInclusion a b

instance (a b : R) : IsOpenImmersion (affineAdditionInclusion a b) := by
  unfold affineAdditionInclusion
  infer_instance

@[reassoc (attr := simp)]
theorem affineAdditionInclusion_fst (a b : R) :
    affineAdditionInclusion a b ≫ pullback.fst (gluedCurveStructure a b) (gluedCurveStructure a b) =
      Spec.map (CommRingCat.ofHom (localFirst a b)) ≫ finiteChartInclusion a b := by
  simp only [affineAdditionInclusion, Category.assoc, finiteChartProductInclusion, pullback.map, pullback.lift_fst,
    pullbackSpecIso_inv_fst_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc (attr := simp)]
theorem affineAdditionInclusion_snd (a b : R) :
    affineAdditionInclusion a b ≫ pullback.snd (gluedCurveStructure a b) (gluedCurveStructure a b) =
      Spec.map (CommRingCat.ofHom (localSecond a b)) ≫ finiteChartInclusion a b := by
  simp only [affineAdditionInclusion, Category.assoc, finiteChartProductInclusion, pullback.map, pullback.lift_snd,
    pullbackSpecIso_inv_snd_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- The secant addition morphism. -/
noncomputable def affineAddition (a b : R) :
    Spec (CommRingCat.of (AffineAdditionRing a b)) ⟶ gluedCurve a b :=
  Spec.map (CommRingCat.ofHom (affineAdditionRingHom a b)) ≫ finiteChartInclusion a b

@[reassoc]
theorem affineAddition_over (a b : R) :
    affineAddition a b ≫ gluedCurveStructure a b =
      affineAdditionInclusion a b ≫ pullback.fst (gluedCurveStructure a b) (gluedCurveStructure a b) ≫
        gluedCurveStructure a b := by
  simp only [affineAddition, affineAdditionInclusion_fst_assoc, Category.assoc, finiteChart_gluedCurveStructure]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact affineAdditionRingHom_constant a b c

section Points

variable {K : Type u} [Field K]
  (a b x₁ y₁ x₂ y₂ : K)
  (h₁ : y₁^2 = x₁^3+a*x₁+b) (h₂ : y₂^2 = x₂^3+a*x₂+b)

private noncomputable def finitePointHom (a b x y : K) (h : y^2 = x^3+a*x+b) :
    FiniteChartRing a b →ₐ[K] K where
  toRingHom := chartHom (finiteEquation a b) (RingHom.id K) x y (by simpa using h)
  commutes' c := by
    change chartHom (finiteEquation a b) (RingHom.id K) x y _ (algebraMap K _ c) = c
    rw [← chartConstants_eq_algebraMap, chartHom_constant]
    rfl

private noncomputable def finiteProductPointHom : FiniteChartProductRing a b →ₐ[K] K :=
  Algebra.TensorProduct.lift (finitePointHom a b x₁ y₁ h₁) (finitePointHom a b x₂ y₂ h₂)
    (fun _ _ => Commute.all _ _)

@[simp]
private theorem finiteProductPointHom_first (z : FiniteChartRing a b) :
    finiteProductPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ (firstTensor a b z) = finitePointHom a b x₁ y₁ h₁ z := by
  change Algebra.TensorProduct.lift _ _ _ (z ⊗ₜ[K] (1 : FiniteChartRing a b)) = _
  simp

@[simp]
private theorem finiteProductPointHom_second (z : FiniteChartRing a b) :
    finiteProductPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ (secondTensor a b z) = finitePointHom a b x₂ y₂ h₂ z := by
  change Algebra.TensorProduct.lift _ _ _ ((1 : FiniteChartRing a b) ⊗ₜ[K] z) = _
  simp

private theorem finiteProductPointHom_difference :
    finiteProductPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ (abscissaDifference a b) = x₁-x₂ := by
  rw [abscissaDifference, map_sub, finiteProductPointHom_first, finiteProductPointHom_second]
  exact congrArg₂ Sub.sub (chartHom_axis ..) (chartHom_axis ..)

variable (hx : x₁ ≠ x₂)

private noncomputable def affineAdditionPointHom : AffineAdditionRing a b →+* K :=
  IsLocalization.Away.lift (abscissaDifference a b)
    (g := (finiteProductPointHom a b x₁ y₁ x₂ y₂ h₁ h₂).toRingHom) (by
    change IsUnit (finiteProductPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ (abscissaDifference a b))
    rw [finiteProductPointHom_difference]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx))

@[simp]
private theorem affineAdditionPointHom_first (z : FiniteChartRing a b) :
    affineAdditionPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ hx (localFirst a b z) =
      finitePointHom a b x₁ y₁ h₁ z := by
  rw [localFirst, RingHom.comp_apply, affineAdditionPointHom, IsLocalization.Away.lift_eq]
  exact finiteProductPointHom_first a b x₁ y₁ x₂ y₂ h₁ h₂ z

@[simp]
private theorem affineAdditionPointHom_second (z : FiniteChartRing a b) :
    affineAdditionPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ hx (localSecond a b z) =
      finitePointHom a b x₂ y₂ h₂ z := by
  rw [localSecond, RingHom.comp_apply, affineAdditionPointHom, IsLocalization.Away.lift_eq]
  exact finiteProductPointHom_second a b x₁ y₁ x₂ y₂ h₁ h₂ z

private theorem affineAdditionPointHom_difference :
    affineAdditionPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ hx (differenceUnit a b) = x₁-x₂ := by
  rw [differenceUnit_val, map_sub, affineAdditionPointHom_first, affineAdditionPointHom_second]
  exact congrArg₂ Sub.sub (chartHom_axis ..) (chartHom_axis ..)

/-- A pair of affine rational points with distinct abscissae lies on the
domain of the secant addition morphism. -/
noncomputable def affineAdditionPoint : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (AffineAdditionRing a b)) :=
  Spec.map (CommRingCat.ofHom (affineAdditionPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ hx))

@[reassoc (attr := simp)]
theorem affineAdditionPoint_fst :
    affineAdditionPoint a b x₁ y₁ x₂ y₂ h₁ h₂ hx ≫ affineAdditionInclusion a b ≫
      pullback.fst (gluedCurveStructure a b) (gluedCurveStructure a b) = affineRationalPoint a b x₁ y₁ h₁ := by
  rw [affineAdditionInclusion_fst, affineAdditionPoint, ← Category.assoc, ← Spec.map_comp, affineRationalPoint]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact affineAdditionPointHom_first a b x₁ y₁ x₂ y₂ h₁ h₂ hx z

@[reassoc (attr := simp)]
theorem affineAdditionPoint_snd :
    affineAdditionPoint a b x₁ y₁ x₂ y₂ h₁ h₂ hx ≫ affineAdditionInclusion a b ≫
      pullback.snd (gluedCurveStructure a b) (gluedCurveStructure a b) = affineRationalPoint a b x₂ y₂ h₂ := by
  rw [affineAdditionInclusion_snd, affineAdditionPoint, ← Category.assoc, ← Spec.map_comp, affineRationalPoint]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact affineAdditionPointHom_second a b x₁ y₁ x₂ y₂ h₁ h₂ hx z

include h₁ h₂ hx in
/-- The point formula for secant addition, with the usual field slope. -/
theorem secant_on_cubic_field :
    let l := (y₁-y₂)/(x₁-x₂)
    let x₃ := secantX x₁ x₂ l
    let y₃ := secantY x₁ y₁ x₃ l
    y₃^2 = x₃^3+a*x₃+b := by
  simpa [secantSlope, div_eq_mul_inv] using
    secant_on_cubic a b x₁ y₁ x₂ y₂ (Units.mk0 (x₁-x₂) (sub_ne_zero.mpr hx)) rfl h₁ h₂

/-- The secant morphism evaluates on rational points as the secant formula. -/
theorem affineAdditionPoint_add :
    let l := (y₁-y₂)/(x₁-x₂)
    let x₃ := secantX x₁ x₂ l
    let y₃ := secantY x₁ y₁ x₃ l
    affineAdditionPoint a b x₁ y₁ x₂ y₂ h₁ h₂ hx ≫ affineAddition a b =
      affineRationalPoint a b x₃ y₃ (secant_on_cubic_field a b x₁ y₁ x₂ y₂ h₁ h₂ hx) := by
  dsimp only
  rw [affineAdditionPoint, affineAddition, ← Category.assoc, ← Spec.map_comp, affineRationalPoint]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply chartHom_ext
  · intro c
    change affineAdditionPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ hx
      (affineAdditionRingHom a b (chartConstants (finiteEquation a b) c)) = _
    rw [affineAdditionRingHom_constant]
    simp [localBase, finitePointHom]
  · change affineAdditionPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ hx
      (affineAdditionRingHom a b (axis (finiteEquation a b))) = _
    simp [affineAdditionRingHom, secantX, secantSlope, div_eq_mul_inv, finitePointHom,
      affineAdditionPointHom_difference]
  · change affineAdditionPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ hx
      (affineAdditionRingHom a b (ordinate (finiteEquation a b))) = _
    simp [affineAdditionRingHom, secantX, secantY, secantSlope, div_eq_mul_inv, finitePointHom,
      affineAdditionPointHom_difference]

/-- Every rational point of the distinct-abscissa open comes from a
pair of coordinate points, each with its abscissa and ordinate in the field. -/
theorem affineAdditionPoint_exists (a b : K)
    (q : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (AffineAdditionRing a b)))
    (hq : q ≫ affineAdditionInclusion a b ≫
      pullback.fst (gluedCurveStructure a b) (gluedCurveStructure a b) ≫ gluedCurveStructure a b = 𝟙 _) :
    ∃ (x₁ y₁ x₂ y₂ : K) (h₁ : y₁^2 = x₁^3+a*x₁+b) (h₂ : y₂^2 = x₂^3+a*x₂+b) (hx : x₁ ≠ x₂),
      q = affineAdditionPoint a b x₁ y₁ x₂ y₂ h₁ h₂ hx := by
  let F := (Spec.preimage q).hom
  have hbase : q ≫ Spec.map (CommRingCat.ofHom (localBase a b)) = 𝟙 _ := by
    rw [affineAdditionInclusion_fst_assoc, finiteChart_gluedCurveStructure, ← Spec.map_comp] at hq
    exact hq
  have hconst (c : K) : F (localBase a b c) = c := by
    have e := congrArg Spec.preimage hbase
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at e
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom e) c
  let f₁ := F.comp (localFirst a b)
  let f₂ := F.comp (localSecond a b)
  let x₁ := f₁ (axis (finiteEquation a b))
  let y₁ := f₁ (ordinate (finiteEquation a b))
  let x₂ := f₂ (axis (finiteEquation a b))
  let y₂ := f₂ (ordinate (finiteEquation a b))
  have hconst₁ (c : K) : f₁ (chartConstants (finiteEquation a b) c) = c := hconst c
  have hconst₂ (c : K) : f₂ (chartConstants (finiteEquation a b) c) = c :=
    (congrArg F (localBase_second a b c)).symm.trans (hconst c)
  have h₁ : y₁^2 = x₁^3+a*x₁+b := by
    simpa only [hconst₁] using finite_chart_equation_map a b f₁
  have h₂ : y₂^2 = x₂^3+a*x₂+b := by
    simpa only [hconst₂] using finite_chart_equation_map a b f₂
  have hx : x₁ ≠ x₂ := by
    apply sub_ne_zero.mp
    have hu := (differenceUnit a b).isUnit.map F
    rw [differenceUnit_val, map_sub] at hu
    exact hu.ne_zero
  refine ⟨x₁, y₁, x₂, y₂, h₁, h₂, hx, ?_⟩
  let G := affineAdditionPointHom a b x₁ y₁ x₂ y₂ h₁ h₂ hx
  have e₁ : f₁ = finitePointHom a b x₁ y₁ h₁ := by
    apply chartHom_ext
    · intro c
      rw [hconst₁]
      exact (chartHom_constant (finiteEquation a b) (RingHom.id K) x₁ y₁ _ c).symm
    · exact (chartHom_axis ..).symm
    · exact (chartHom_ordinate ..).symm
  have e₂ : f₂ = finitePointHom a b x₂ y₂ h₂ := by
    apply chartHom_ext
    · intro c
      rw [hconst₂]
      exact (chartHom_constant (finiteEquation a b) (RingHom.id K) x₂ y₂ _ c).symm
    · exact (chartHom_axis ..).symm
    · exact (chartHom_ordinate ..).symm
  have eqFirst (z : FiniteChartRing a b) : F (localFirst a b z) = G (localFirst a b z) :=
    (RingHom.congr_fun e₁ z).trans
      (affineAdditionPointHom_first a b x₁ y₁ x₂ y₂ h₁ h₂ hx z).symm
  have eqSecond (z : FiniteChartRing a b) : F (localSecond a b z) = G (localSecond a b z) :=
    (RingHom.congr_fun e₂ z).trans
      (affineAdditionPointHom_second a b x₁ y₁ x₂ y₂ h₁ h₂ hx z).symm
  have eq : F = G := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (abscissaDifference a b))
    apply RingHom.ext
    intro z
    change F (loc a b z) = G (loc a b z)
    induction z using TensorProduct.inductionOn with
    | tmul t u =>
      have ht : t ⊗ₜ[K] u = (firstTensor a b t) * (secondTensor a b u) := by
        change t ⊗ₜ[K] u = (t ⊗ₜ[K] 1) * (1 ⊗ₜ[K] u)
        simp
      rw [ht]
      simp only [map_mul]
      exact congrArg₂ (· * ·) (eqFirst t) (eqSecond u)
    | add z w hz hw =>
      simp only [map_add, hz, hw]
  rw [← Spec.map_preimage q]
  exact congrArg (fun f : AffineAdditionRing a b →+* K => Spec.map (CommRingCat.ofHom f)) eq

end Points

section MathlibAddition

variable {K : Type*} [Field K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K)

/-- The affine point group law uses the secant coordinates on this open. -/
theorem add_coordinates_of_ne (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) {x₁ y₁ x₂ y₂ : K} (h₁ : W.Nonsingular x₁ y₁)
    (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    let l := (y₁-y₂)/(x₁-x₂)
    let x₃ := secantX x₁ x₂ l
    let y₃ := secantY x₁ y₁ x₃ l
    ∃ h₃ : W.Nonsingular x₃ y₃,
      (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
        (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
        (WeierstrassCurve.Affine.Point.some x₃ y₃ h₃) := by
  dsimp only
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have hx₃ (l : K) : W.addX x₁ x₂ l = secantX x₁ x₂ l := by
    simp [secantX, short₁, short₂]
  have hy₃ (l : K) : W.addY x₁ x₂ y₁ l = secantY x₁ y₁ (secantX x₁ x₂ l) l := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, hx₃, short₁, short₃, zero_mul, sub_zero, secantY]
    ring
  have samePoint (x y x' y' : K) (h : W.Nonsingular x y) (ex : x = x') (ey : y = y') :
      ∃ h' : W.Nonsingular x' y', WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some x' y' h' := by
    subst x' y'
    exact ⟨h, rfl⟩
  apply samePoint
  · rw [hx₃, WeierstrassCurve.Affine.slope_of_X_ne hx]
  · rw [hy₃, WeierstrassCurve.Affine.slope_of_X_ne hx]


/-- The scheme secant morphism agrees with the Weierstrass point group law. -/
theorem affineAdditionPoint_add_weierstrass [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    affineAdditionPoint W.a₄ W.a₆ x₁ y₁ x₂ y₂
      (weierstrass_nonsingular_on_shortEquation W short₁ short₂ short₃ h₁)
      (weierstrass_nonsingular_on_shortEquation W short₁ short₂ short₃ h₂) hx ≫
      affineAddition W.a₄ W.a₆ =
    (weierstrassRationalPointEquiv W short₁ short₂ short₃
      ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
        (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))).val := by
  obtain ⟨h₃, hsum⟩ := add_coordinates_of_ne W short₁ short₂ short₃ h₁ h₂ hx
  rw [hsum, weierstrassRationalPointEquiv_some]
  exact affineAdditionPoint_add ..

end MathlibAddition

end SemaevGeometry.Abscissa
