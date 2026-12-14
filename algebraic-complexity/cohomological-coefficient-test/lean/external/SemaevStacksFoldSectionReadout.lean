module

public import SemaevStacksFoldSectionMultiplication
public import SemaevStacksFoldRationalSection
public import SemaevStacksBoxUnitValue

/-! The expression for a pure section gives its actual value on the product. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.Tag01VSPullbackTensor
open Stacks.PullbackTensorCoherence (oneSec)

universe u

namespace SemaevGeometry.StacksProduct

variable {K : Type u} [Field K]

attribute [local instance] strictModules

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the monoidal product section at one gives the recursively formed pure section. -/
theorem foldSectionHom_app_one (X : Over (Spec (.of K))) {n : ℕ}
    {F : Fin n → X.left.Modules} (s : ∀ i, 𝟙_ X.left.Modules ⟶ F i) :
    (foldSectionHom X s).val.app (op ⊤) (oneSec (foldProduct X n).left.toRingedSpace (op ⊤)) =
      foldSection X F (fun i => (s i).val.app (op ⊤) (oneSec X.left.toRingedSpace (op ⊤))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let Y := foldProduct X n
    let tail := foldSectionHom X (fun i => s i.succ)
    let Ft := foldBox X (fun i => F i.succ)
    have hU : (⊤ : (pullback X.hom Y.hom).Opens) ≤ pullback.fst X.hom Y.hom ⁻¹ᵁ ⊤ := by simp
    have hV : (⊤ : (pullback X.hom Y.hom).Opens) ≤ pullback.snd X.hom Y.hom ⁻¹ᵁ ⊤ := by simp
    change (boxSectionHom X.hom Y.hom (s 0) tail).val.app (op ⊤) _ =
      externalTensorSection X.hom Y.hom (F 0) Ft ((s 0).val.app (op ⊤) (oneSec _ (op ⊤)))
        (foldSection X (fun i => F i.succ) (fun i => (s i.succ).val.app (op ⊤) (oneSec _ (op ⊤))))
        ⊤ hU hV
    let head := (s 0).val.app (op ⊤) (oneSec X.left.toRingedSpace (op ⊤))
    exact (boxSectionHom_app_one X.hom Y.hom (s 0) tail ⊤ ⊤ ⊤ hU hV).trans
      (congrArg (fun tailValue => externalTensorSection X.hom Y.hom (F 0) Ft head tailValue ⊤ hU hV)
        (ih (fun i => s i.succ)))

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.foldSectionHom_app_one
