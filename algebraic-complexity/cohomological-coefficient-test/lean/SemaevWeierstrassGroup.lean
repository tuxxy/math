module

public import SemaevShiftedAddition
public import SemaevCurveNegation
public import SemaevGroupFromPoints

/-!
# The Weierstrass group object over its coefficient field

The shifted secant addition and chart negation on the glued model induce
the group laws by extensionality on rational points.
-/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)

local notation "SpecK" => Spec (CommRingCat.of K)
local notation "O" => Over SpecK
local notation "E" => curveOverBase W.a₄ W.a₆
local notation "π" => gluedCurveStructure W.a₄ W.a₆
local notation "S" => CurveSquare W.a₄ W.a₆
local notation "φ" => weierstrassOverPointEquiv W short₁ short₂ short₃

omit [W.IsElliptic] in
private theorem tensor_isPullback :
    IsPullback (fst E E).left (snd E E).left π π :=
  Over.isPullback_of_binaryFan_isLimit _ (tensorProductIsBinaryProduct E E)

private noncomputable abbrev tensorSquareIso : (E ⊗ E).left ≅ S :=
  (tensor_isPullback W).isoPullback

omit [W.IsElliptic] in
private theorem tensorSquareIso_hom_fst :
    (tensorSquareIso W).hom ≫ pullback.fst π π = (fst E E).left :=
  (tensor_isPullback W).isoPullback_hom_fst

omit [W.IsElliptic] in
private theorem tensorSquareIso_hom_snd :
    (tensorSquareIso W).hom ≫ pullback.snd π π = (snd E E).left :=
  (tensor_isPullback W).isoPullback_hom_snd

private theorem lift_to_square (P Q : W.Point) :
    (lift (φ P) (φ Q)).left ≫ (tensorSquareIso W).hom = pairPoint W short₁ short₂ short₃ P Q := by
  apply pullback.hom_ext
  · rw [Category.assoc, tensorSquareIso_hom_fst, pairPoint_fst]
    rw [← weierstrassOverPointEquiv_left]
    exact congrArg (fun p : 𝟙_ O ⟶ E => p.left) (lift_fst (φ P) (φ Q))
  · rw [Category.assoc, tensorSquareIso_hom_snd, pairPoint_snd]
    rw [← weierstrassOverPointEquiv_left]
    exact congrArg (fun p : 𝟙_ O ⟶ E => p.left) (lift_snd (φ P) (φ Q))

/-- Negation on the concrete Weierstrass model considered over the coefficient field. -/
noncomputable abbrev internalInverse (a b : K) : curveOverBase a b ⟶ curveOverBase a b :=
  curveNegationOver a b

private theorem weierstrassOrigin_point : curveOriginOver W.a₄ W.a₆ = φ 0 := by
  apply Over.OverMorphism.ext
  rw [curveOriginOver_left, weierstrassOverPointEquiv_left, weierstrassRationalPointEquiv_zero]

private theorem weierstrassNegation_point (P : W.Point) :
    φ P ≫ internalInverse W.a₄ W.a₆ = φ (-P) := by
  apply Over.OverMorphism.ext
  change (φ P).left ≫ (curveNegationOver W.a₄ W.a₆).left = _
  rw [curveNegationOver_left, weierstrassOverPointEquiv_left,
    weierstrassOverPointEquiv_left]
  exact curveNegation_weierstrass W short₁ short₂ short₃ P

/-- The point identification in multiplicative notation for the internal group laws. -/
noncomputable def multPointEquiv : (𝟙_ O ⟶ E) ≃ Multiplicative W.Point :=
  (φ).symm.trans Multiplicative.ofAdd

theorem multPointEquiv_origin :
    multPointEquiv W short₁ short₂ short₃ (curveOriginOver W.a₄ W.a₆) = 1 := by
  unfold multPointEquiv
  rw [weierstrassOrigin_point W short₁ short₂ short₃, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem multPointEquiv_inv (p : 𝟙_ O ⟶ E) :
    multPointEquiv W short₁ short₂ short₃ (p ≫ internalInverse W.a₄ W.a₆) =
      (multPointEquiv W short₁ short₂ short₃ p)⁻¹ := by
  obtain ⟨P, rfl⟩ := (φ).surjective p
  rw [weierstrassNegation_point]
  simp only [multPointEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

section Multiplication

variable [IsAlgClosed K] [DecidableEq K]
  [IsSeparated (gluedCurveStructure W.a₄ W.a₆)] [IsReduced (CurveSquare W.a₄ W.a₆)]

/-- The global addition of the glued curve over the coefficient field. -/
noncomputable def weierstrassMultiplication : E ⊗ E ⟶ E :=
  Over.homMk ((tensorSquareIso W).hom ≫ weierstrassAddition W short₁ short₂ short₃) (by
    change (_ ≫ weierstrassAddition W short₁ short₂ short₃) ≫ π = (E ⊗ E).hom
    rw [Category.assoc, weierstrassAddition_over, ← Category.assoc, tensorSquareIso_hom_fst]
    exact Over.w (fst E E))

/-- The internal multiplication realizes addition of Weierstrass points. -/
theorem weierstrassMultiplication_point (P Q : W.Point) :
    lift (φ P) (φ Q) ≫ weierstrassMultiplication W short₁ short₂ short₃ = φ (P+Q) := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, weierstrassOverPointEquiv_left]
  change (lift (φ P) (φ Q)).left ≫
    (tensorSquareIso W).hom ≫ weierstrassAddition W short₁ short₂ short₃ = _
  rw [← Category.assoc, lift_to_square, weierstrassAddition_apply]

theorem multPointEquiv_mul (p q : 𝟙_ O ⟶ E) :
    multPointEquiv W short₁ short₂ short₃ (lift p q ≫ weierstrassMultiplication W short₁ short₂ short₃) =
      multPointEquiv W short₁ short₂ short₃ p * multPointEquiv W short₁ short₂ short₃ q := by
  obtain ⟨P, rfl⟩ := (φ).surjective p
  obtain ⟨Q, rfl⟩ := (φ).surjective q
  rw [weierstrassMultiplication_point]
  simp only [multPointEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

variable (ext₁ : UnitPointsDetermine (curveOverBase W.a₄ W.a₆) (curveOverBase W.a₄ W.a₆))
  (ext₃ : UnitPointsDetermine ((curveOverBase W.a₄ W.a₆ ⊗ curveOverBase W.a₄ W.a₆) ⊗
    curveOverBase W.a₄ W.a₆) (curveOverBase W.a₄ W.a₆))

/-- A group law on the concrete scheme from extensionality of morphisms
on its first and third powers. -/
@[expose, instance_reducible]
noncomputable def weierstrassGrpObj : GrpObj E :=
  grpObjOfPointLaw E (multPointEquiv W short₁ short₂ short₃)
    (curveOriginOver W.a₄ W.a₆) (weierstrassMultiplication W short₁ short₂ short₃)
    (curveNegationOver W.a₄ W.a₆) (multPointEquiv_origin W short₁ short₂ short₃)
    (multPointEquiv_mul W short₁ short₂ short₃) (multPointEquiv_inv W short₁ short₂ short₃) ext₁ ext₃

/-- The concrete internal group law is commutative. -/
theorem weierstrassGrpObj_isComm (ext₂ : UnitPointsDetermine (E ⊗ E) E) :
    letI := weierstrassGrpObj W short₁ short₂ short₃ ext₁ ext₃
    IsCommMonObj E :=
  grpObjOfPointLaw_comm E (multPointEquiv W short₁ short₂ short₃)
    (curveOriginOver W.a₄ W.a₆) (weierstrassMultiplication W short₁ short₂ short₃)
    (curveNegationOver W.a₄ W.a₆) (multPointEquiv_origin W short₁ short₂ short₃)
    (multPointEquiv_mul W short₁ short₂ short₃) (multPointEquiv_inv W short₁ short₂ short₃) ext₁ ext₃ ext₂

/-- The rational-point equivalence respects the concrete group law. -/
noncomputable def weierstrassPointAddEquiv :
    letI := weierstrassGrpObj W short₁ short₂ short₃ ext₁ ext₃
    W.Point ≃+ Additive (𝟙_ O ⟶ E) := by
  letI := weierstrassGrpObj W short₁ short₂ short₃ ext₁ ext₃
  exact {
    toEquiv := (φ).trans Additive.ofMul
    map_add' := fun P Q => congrArg Additive.ofMul
      (weierstrassMultiplication_point W short₁ short₂ short₃ P Q).symm }

@[simp]
theorem weierstrassPointAddEquiv_apply (P : W.Point) :
    letI := weierstrassGrpObj W short₁ short₂ short₃ ext₁ ext₃
    weierstrassPointAddEquiv W short₁ short₂ short₃ ext₁ ext₃ P = Additive.ofMul (φ P) := by
  unfold weierstrassPointAddEquiv
  rfl

end Multiplication

omit [W.IsElliptic] in
/-- The square is integral once the structure morphism is geometrically integral,
flat, and universally open. -/
theorem weierstrassSquare_isIntegral [GeometricallyIntegral π] [Flat π] [UniversallyOpen π] :
    IsIntegral S := by
  have : IsIntegral (gluedCurve W.a₄ W.a₆) := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : LocallyOfFiniteType π := gluedCurveStructure_locallyOfFiniteType W.a₄ W.a₆
  have : IsLocallyNoetherian (gluedCurve W.a₄ W.a₆) := LocallyOfFiniteType.isLocallyNoetherian π
  infer_instance

omit [W.IsElliptic] in
/-- The concrete Weierstrass model satisfies pointwise extensionality on the
powers used in the internal group axioms. -/
theorem weierstrassPointLawExtensionality [IsAlgClosed K] [GeometricallyIntegral π] [Flat π]
    [UniversallyOpen π] [IsSeparated π] :
    UnitPointsDetermine E E ∧ UnitPointsDetermine (E ⊗ E) E ∧ UnitPointsDetermine ((E ⊗ E) ⊗ E) E := by
  have : LocallyOfFiniteType (E).hom := gluedCurveStructure_locallyOfFiniteType W.a₄ W.a₆
  have : IsSeparated (E).hom := by change IsSeparated π; infer_instance
  have : GeometricallyIntegral (E).hom := by change GeometricallyIntegral π; infer_instance
  have : Flat (E).hom := by change Flat π; infer_instance
  have : UniversallyOpen (E).hom := by change UniversallyOpen π; infer_instance
  exact over_point_law_extensionality E

section Geometry

variable [IsAlgClosed K] [DecidableEq K]
  [IsSeparated (gluedCurveStructure W.a₄ W.a₆)]
  [GeometricallyIntegral (gluedCurveStructure W.a₄ W.a₆)]
  [Flat (gluedCurveStructure W.a₄ W.a₆)]
  [UniversallyOpen (gluedCurveStructure W.a₄ W.a₆)]

/-- The internal group on the concrete model when its structure morphism
has the geometric hypotheses needed for the rational-point argument. -/
@[expose, instance_reducible]
noncomputable def weierstrassGrpObjOfGeometry : GrpObj E := by
  letI := weierstrassSquare_isIntegral W
  let h := weierstrassPointLawExtensionality W
  exact weierstrassGrpObj W short₁ short₂ short₃ h.1 h.2.2

/-- The group identity is the origin section on the reciprocal chart. -/
theorem weierstrassGrpObjOfGeometry_one_left :
    letI := weierstrassGrpObjOfGeometry W short₁ short₂ short₃
    (1 : 𝟙_ O ⟶ E).left = originRationalPoint W.a₄ W.a₆ := by
  exact curveOriginOver_left W.a₄ W.a₆

theorem weierstrassGrpObjOfGeometry_isComm :
    letI := weierstrassGrpObjOfGeometry W short₁ short₂ short₃
    IsCommMonObj E := by
  let := weierstrassSquare_isIntegral W
  let h := weierstrassPointLawExtensionality W
  change letI := weierstrassGrpObj W short₁ short₂ short₃ h.1 h.2.2; IsCommMonObj E
  exact weierstrassGrpObj_isComm W short₁ short₂ short₃ h.1 h.2.2 h.2.1

/-- The additive point identification for the geometric group construction. -/
noncomputable def weierstrassPointAddEquivOfGeometry :
    letI := weierstrassGrpObjOfGeometry W short₁ short₂ short₃
    W.Point ≃+ Additive (𝟙_ O ⟶ E) := by
  letI := weierstrassSquare_isIntegral W
  let h := weierstrassPointLawExtensionality W
  exact weierstrassPointAddEquiv W short₁ short₂ short₃ h.1 h.2.2

theorem weierstrassPointAddEquivOfGeometry_apply (P : W.Point) :
    letI := weierstrassGrpObjOfGeometry W short₁ short₂ short₃
    weierstrassPointAddEquivOfGeometry W short₁ short₂ short₃ P = Additive.ofMul (φ P) := by
  rfl

end Geometry

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.weierstrassGrpObj_isComm
#print axioms SemaevGeometry.Abscissa.weierstrassPointAddEquiv
#print axioms SemaevGeometry.Abscissa.weierstrassGrpObjOfGeometry_isComm
#print axioms SemaevGeometry.Abscissa.weierstrassGrpObjOfGeometry_one_left
