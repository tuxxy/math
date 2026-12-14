module

public import SemaevStacksBoxMonoidal

/-! Evaluate a section represented by a map from the structure sheaf. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u

attribute [local instance] strictModules

set_option backward.isDefEq.respectTransparency false in
/-- Reading the global value of a section takes finite sums of maps to sums
of global values. -/
theorem sectionHom_eval_top_sum {Y : Scheme.{u}} (L : Y.Modules)
    {J : Type*} (s : Finset J) (m : J → (𝟙_ Y.Modules ⟶ L)) :
    (L.unitHomEquiv (∑ j ∈ s, m j)).eval (op ⊤) =
      ∑ j ∈ s, (L.unitHomEquiv (m j)).eval (op ⊤) := by
  let value : (𝟙_ Y.Modules ⟶ L) →+ Γ(L, ⊤) :=
    { toFun := fun f => (L.unitHomEquiv f).eval (op ⊤)
      map_zero' := by rfl
      map_add' := by intros; rfl }
  exact map_sum value m s

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.sectionHom_eval_top_sum
