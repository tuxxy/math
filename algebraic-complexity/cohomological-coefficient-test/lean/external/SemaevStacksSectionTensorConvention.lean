module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafWorldBridge
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalInduced
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The tensor conventions for the product sections and the Cartier sequence
give the same multiplication morphism. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.SheafOfModules

universe u

set_option backward.isDefEq.respectTransparency false in
theorem sectionMultiply_strict_eq_induced (X : Scheme.{u}) (L M : X.Modules)
    (s : SheafOfModules.unit X.ringCatSheaf ⟶ L) :
    (letI : MonoidalCategory X.Modules := Stacks.TensorSheafWorld.monoidalCategory X.sheaf
     (ρ_ M).inv ≫ M ◁ s) =
    (letI : MonoidalCategory X.Modules := sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
     (ρ_ M).inv ≫ M ◁ s) := by
  let O := X.sheaf.obj
  let hO := X.ringCatSheaf.property
  have right :
      (letI : MonoidalCategory X.Modules := Stacks.TensorSheafWorld.monoidalCategory X.sheaf; ρ_ M) =
      (letI : MonoidalCategory X.Modules := sheafTensorMonoidal O hO; ρ_ M) := by
    apply Iso.ext
    exact (Strict.rightUnitor_hom_aux O hO M).symm.trans
      (tensorProductRightUnitor_eq_comparison O hO M).symm
  have whisker :
      (letI : MonoidalCategory X.Modules := Stacks.TensorSheafWorld.monoidalCategory X.sheaf; M ◁ s) =
      (letI : MonoidalCategory X.Modules := sheafTensorMonoidal O hO; M ◁ s) :=
    (sheafifyWhiskerLeft_eq_comparison O hO M s).symm
  exact congrArg₂ (· ≫ ·) (congrArg Iso.inv right) whisker

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.sectionMultiply_strict_eq_induced
