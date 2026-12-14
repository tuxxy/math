module

public import SemaevRationalMorphisms

/-!
# Group objects from their rational point laws

For reduced schemes over an algebraically closed field, the group axioms can
be checked on rational-point identities once the operations are morphisms.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

namespace SemaevGeometry

universe v u w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Every map to the target is determined by its values on the unit points of
the source. -/
@[expose] def UnitPointsDetermine (X E : C) : Prop :=
  ∀ ⦃f g : X ⟶ E⦄, (∀ p : 𝟙_ C ⟶ X, p ≫ f = p ≫ g) → f = g

theorem UnitPointsDetermine.of_iso {X Y E : C} (iso : X ≅ Y)
    (h : UnitPointsDetermine Y E) : UnitPointsDetermine X E := by
  intro f g same
  apply (cancel_epi iso.inv).mp
  apply h
  intro p
  simpa only [Category.assoc] using same (p ≫ iso.inv)

section GroupObject

variable (E : C) {G : Type w} [CommGroup G]
    (point : (𝟙_ C ⟶ E) ≃ G)
    (unit : 𝟙_ C ⟶ E) (mul : E ⊗ E ⟶ E) (inv : E ⟶ E)
    (unitPoint : point unit = 1)
    (mulPoint : ∀ p q, point (lift p q ≫ mul) = point p * point q)
    (invPoint : ∀ p, point (p ≫ inv) = (point p)⁻¹)
    (ext₁ : UnitPointsDetermine E E)
    (ext₃ : UnitPointsDetermine ((E ⊗ E) ⊗ E) E)

private theorem point_to_unit (X : C) (p : 𝟙_ C ⟶ X) : p ≫ toUnit X = 𝟙 _ :=
  isTerminalTensorUnit.hom_ext _ _

/-- An affine or global formula for the point group law determines a group
object once the relevant morphisms are determined by unit points. -/
@[expose, instance_reducible]
def grpObjOfPointLaw : GrpObj E where
  one := unit
  mul := mul
  one_mul := by
    apply UnitPointsDetermine.of_iso (λ_ E) ext₁
    intro p
    let q := p ≫ snd _ _
    have hp : p = lift (𝟙 _) q := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa using isTerminalTensorUnit.hom_ext (p ≫ fst _ _) (𝟙 _)
      · simp [q]
    rw [hp]
    apply point.injective
    simp only [← Category.assoc, lift_whiskerRight, Category.id_comp,
      lift_leftUnitor_hom, mulPoint, unitPoint, one_mul]
  mul_one := by
    apply UnitPointsDetermine.of_iso (ρ_ E) ext₁
    intro p
    let q := p ≫ fst _ _
    have hp : p = lift q (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [q]
      · simpa using isTerminalTensorUnit.hom_ext (p ≫ snd _ _) (𝟙 _)
    rw [hp]
    apply point.injective
    simp only [← Category.assoc, lift_whiskerLeft, Category.id_comp,
      lift_rightUnitor_hom, mulPoint, unitPoint, mul_one]
  mul_assoc := by
    apply ext₃
    intro p
    let q := p ≫ fst _ _
    let x := q ≫ fst _ _
    let y := q ≫ snd _ _
    let z := p ≫ snd _ _
    have hp : p = lift (lift x y) z := calc
      p = lift q z := (lift_comp_fst_snd p).symm
      _ = lift (lift x y) z := congrArg (fun q' => lift q' z) (lift_comp_fst_snd q).symm
    rw [hp]
    apply point.injective
    simp only [← Category.assoc, lift_whiskerRight, lift_lift_associator_hom, lift_whiskerLeft,
      mulPoint, mul_assoc]
  inv := inv
  left_inv := by
    apply ext₁
    intro p
    apply point.injective
    simp only [← Category.assoc, comp_lift, Category.comp_id, point_to_unit, Category.id_comp,
      mulPoint, invPoint, unitPoint, inv_mul_cancel]
  right_inv := by
    apply ext₁
    intro p
    apply point.injective
    simp only [← Category.assoc, comp_lift, Category.comp_id, point_to_unit, Category.id_comp,
      mulPoint, invPoint, unitPoint, mul_inv_cancel]

variable [BraidedCategory C] (ext₂ : UnitPointsDetermine (E ⊗ E) E)

include ext₂ in
theorem grpObjOfPointLaw_comm :
    letI := grpObjOfPointLaw E point unit mul inv unitPoint mulPoint invPoint ext₁ ext₃
    IsCommMonObj E := by
  let := grpObjOfPointLaw E point unit mul inv unitPoint mulPoint invPoint ext₁ ext₃
  constructor
  change (β_ E E).hom ≫ mul = mul
  apply ext₂
  intro p
  let l := p ≫ fst _ _
  let r := p ≫ snd _ _
  have hp : p = lift l r := (lift_comp_fst_snd p).symm
  rw [hp]
  apply point.injective
  simp only [← Category.assoc, lift_braiding_hom, mulPoint, mul_comm]

end GroupObject

section Schemes

variable {K : Type u} [Field K]

local notation "SpecK" => Spec (CommRingCat.of K)

private theorem tensor_isPullback (E F : Over SpecK) :
    IsPullback (fst E F).left (snd E F).left E.hom F.hom :=
  Over.isPullback_of_binaryFan_isLimit _ (tensorProductIsBinaryProduct E F)

private theorem over_tensor_locallyOfFiniteType (E F : Over SpecK) [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType F.hom] : LocallyOfFiniteType (E ⊗ F).hom := by
  have : LocallyOfFiniteType (fst E F).left :=
    MorphismProperty.of_isPullback (tensor_isPullback E F).flip inferInstance
  rw [← Over.w (fst E F)]
  infer_instance

private theorem over_tensor_isIntegral (E F : Over SpecK)
    [IsIntegral E.left] [IsLocallyNoetherian E.left]
    [GeometricallyIntegral F.hom] [Flat F.hom] [UniversallyOpen F.hom] :
    IsIntegral (E ⊗ F).left := by
  let iso := (tensor_isPullback E F).isoPullback
  have : IsIntegral (pullback E.hom F.hom) := inferInstance
  exact IsIntegral.of_isIso iso.inv

variable [IsAlgClosed K]

/-- Rational-point extensionality with the chosen Cartesian unit as the
source of points. -/
theorem over_unitPointsDetermine (X Y : Over SpecK)
    [IsReduced X.left] [LocallyOfFiniteType X.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] : UnitPointsDetermine X Y := by
  intro f g eq
  apply over_hom_ext_rationalPoints
  let iso := (isTerminalTensorUnit (C := Over SpecK)).uniqueUpToIso (Over.mkIdTerminal (X := SpecK))
  intro p
  apply (cancel_epi iso.hom).mp
  simpa only [Category.assoc] using eq (iso.hom ≫ p)

/-- The single, double, and triple powers needed for the group laws all
satisfy rational-point extensionality. -/
theorem over_point_law_extensionality (E : Over SpecK)
    [IsSeparated E.hom] [LocallyOfFiniteType E.hom]
    [GeometricallyIntegral E.hom] [Flat E.hom] [UniversallyOpen E.hom] :
    UnitPointsDetermine E E ∧ UnitPointsDetermine (E ⊗ E) E ∧
      UnitPointsDetermine ((E ⊗ E) ⊗ E) E := by
  have : IsIntegral E.left := GeometricallyIntegral.isIntegral_of_subsingleton E.hom
  have : IsLocallyNoetherian E.left := LocallyOfFiniteType.isLocallyNoetherian E.hom
  have : IsIntegral (E ⊗ E).left := over_tensor_isIntegral E E
  have : LocallyOfFiniteType (E ⊗ E).hom := over_tensor_locallyOfFiniteType E E
  have : IsLocallyNoetherian (E ⊗ E).left := LocallyOfFiniteType.isLocallyNoetherian (E ⊗ E).hom
  have : IsIntegral ((E ⊗ E) ⊗ E).left := over_tensor_isIntegral (E ⊗ E) E
  have : LocallyOfFiniteType ((E ⊗ E) ⊗ E).hom := over_tensor_locallyOfFiniteType (E ⊗ E) E
  exact ⟨over_unitPointsDetermine E E, over_unitPointsDetermine (E ⊗ E) E,
    over_unitPointsDetermine ((E ⊗ E) ⊗ E) E⟩

end Schemes

end SemaevGeometry
