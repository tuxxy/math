module

public import SemaevStacksProductSections
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafWorldBridge
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LeftDualSheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! The section and multiplication maps of an external product. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open Stacks.Tag01VSPullbackTensor
open Stacks.PullbackTensorCoherence (pullbackComparisonMonoidal pullbackUnitComparison)

universe u v w x

namespace SemaevGeometry.StacksProduct

abbrev strictModules (Z : Scheme.{u}) : MonoidalCategory Z.Modules :=
  Stacks.TensorSheafWorld.monoidalCategory Z.sheaf

attribute [local instance] strictModules

local instance braidedStrictModules (Z : Scheme.{u}) : BraidedCategory Z.Modules :=
  Stacks.SheafOfModules.Strict.braidedCategory Z.sheaf.obj Z.ringCatSheaf.property

/-- Multiplication by a section represented as a map from the unit sheaf. -/
@[expose] def sectionMultiply {Z : Scheme.{u}} (M : Z.Modules) {L : Z.Modules} (s : 𝟙_ Z.Modules ⟶ L) :
    M ⟶ M ⊗ L :=
  (ρ_ M).inv ≫ M ◁ s

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- External tensor product as a monoidal functor on the two factors. -/
abbrev boxFunctor : (X.Modules × Y.Modules) ⥤ (pullback f g).Modules :=
  ((Scheme.Modules.pullback (pullback.fst f g)).prod (Scheme.Modules.pullback (pullback.snd f g))) ⋙
    MonoidalCategory.tensor (pullback f g).Modules

local instance boxFunctorMonoidal : (boxFunctor f g).Monoidal := by
  letI : (Scheme.Modules.pullback (pullback.fst f g)).Monoidal :=
    pullbackComparisonMonoidal (pullback.fst f g).toLRSHom.toShHom
  letI : (Scheme.Modules.pullback (pullback.snd f g)).Monoidal :=
    pullbackComparisonMonoidal (pullback.snd f g).toLRSHom.toShHom
  infer_instance

/-- The tensor comparison used in the multiplication formula. -/
def boxTensorIso (F G : X.Modules × Y.Modules) :
    (boxFunctor f g).obj F ⊗ (boxFunctor f g).obj G ≅ (boxFunctor f g).obj (F ⊗ G) :=
  asIso (μ (boxFunctor f g) F G)

set_option backward.isDefEq.respectTransparency false in
/-- The functor action is the map used in the product Čech comparison. -/
theorem boxFunctor_map {F F' : X.Modules} {G G' : Y.Modules} (α : F ⟶ F') (β : G ⟶ G') :
    (boxFunctor f g).map ((α, β) : (F, G) ⟶ (F', G')) = boxHom f g α β := by
  change (Scheme.Modules.pullback (pullback.fst f g)).map α ⊗ₘ
      (Scheme.Modules.pullback (pullback.snd f g)).map β = _
  unfold boxHom
  let Z := pullback f g
  let α' := (Scheme.Modules.pullback (pullback.fst f g)).map α
  let β' := (Scheme.Modules.pullback (pullback.snd f g)).map β
  refine (Stacks.SheafOfModules.Strict.tensorHom_eq_sheafifyMap
    Z.sheaf.obj Z.ringCatSheaf.property α' β').trans ?_
  refine (congrArg _ (Stacks.TensorSheafWorld.tensorHom_eq_monoidalTensorHom
    Z.sheaf α'.val β'.val).symm).trans ?_
  exact (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map Z.sheaf α' β').symm

/-- The external product section, as a map out of the structure sheaf. -/
def boxSectionHom {L : X.Modules} {M : Y.Modules}
    (a : 𝟙_ X.Modules ⟶ L) (b : 𝟙_ Y.Modules ⟶ M) :
    𝟙_ (pullback f g).Modules ⟶ (boxFunctor f g).obj (L, M) :=
  ε (boxFunctor f g) ≫ (boxFunctor f g).map ((a, b) : (𝟙_ X.Modules, 𝟙_ Y.Modules) ⟶ (L,M))

set_option backward.isDefEq.respectTransparency false in
/-- The structure-sheaf map of the strong monoidal pullback. -/
@[expose] def pullbackUnitComparisonInv {V W : Scheme.{u}} (p : V ⟶ W) :
    𝟙_ V.Modules ⟶ (Scheme.Modules.pullback p).obj (𝟙_ W.Modules) := by
  let h := p.toLRSHom.toShHom
  letI := Stacks.PullbackTensorCoherence.isIso_pullbackUnitComparison h
  exact inv (pullbackUnitComparison h)

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unit of the external product is the tensor of the two pullback unit comparisons. -/
theorem boxSectionHom_eq {L : X.Modules} {M : Y.Modules}
    (a : 𝟙_ X.Modules ⟶ L) (b : 𝟙_ Y.Modules ⟶ M) :
    boxSectionHom f g a b =
      (λ_ (𝟙_ (pullback f g).Modules)).inv ≫
        ((pullbackUnitComparisonInv (pullback.fst f g)) ⊗ₘ
          (pullbackUnitComparisonInv (pullback.snd f g))) ≫ boxHom f g a b := by
  rw [boxSectionHom, boxFunctor_map]
  rw [← Category.assoc]
  rfl

section

variable {C : Type v} [Category.{w} C] [MonoidalCategory C]
variable {D : Type u} [Category.{x} D] [MonoidalCategory D]

/-- A lax monoidal functor carries multiplication by a section to multiplication by its image,
followed by the tensor comparison. -/
theorem map_sectionMultiply (H : C ⥤ D) [H.LaxMonoidal] (F L : C) (s : 𝟙_ C ⟶ L) :
    H.map ((ρ_ F).inv ≫ F ◁ s) =
      (ρ_ (H.obj F)).inv ≫ H.obj F ◁ (ε H ≫ H.map s) ≫ μ H F L := by
  rw [H.map_comp, ← right_unitality_inv H F, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, μ_natural_right]

end

set_option maxRecDepth 2000 in
/-- Product of the two multiplication maps, with the canonical tensor comparison. -/
theorem boxHom_sectionMultiply (F : X.Modules) (G : Y.Modules) {L : X.Modules} {M : Y.Modules}
    (a : 𝟙_ X.Modules ⟶ L) (b : 𝟙_ Y.Modules ⟶ M) :
    boxHom f g (sectionMultiply F a) (sectionMultiply G b) =
      sectionMultiply ((boxFunctor f g).obj (F,G)) (boxSectionHom f g a b) ≫
        (boxTensorIso f g (F,G) (L,M)).hom := by
  refine (boxFunctor_map f g (sectionMultiply F a) (sectionMultiply G b)).symm.trans ?_
  exact map_sectionMultiply (boxFunctor f g) (F,G) (L,M) (a,b)

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.boxHom_sectionMultiply
