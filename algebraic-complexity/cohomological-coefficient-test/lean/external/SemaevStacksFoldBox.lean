module

public import SemaevStacksProductSections
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-! Finite external tensor products of coefficient sheaves over a field. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Tag01VSPullbackTensor

universe u

namespace SemaevGeometry.StacksProduct

variable {k : Type u} [Field k]

/-- The iterated scheme product over the ground field, spelt as binary pullbacks. -/
def foldProduct (X : Over (Spec (.of k))) : ℕ → Over (Spec (.of k))
  | 0 => Over.mk (𝟙 _)
  | n+1 => Over.mk (pullback.fst X.hom (foldProduct X n).hom ≫ X.hom)

/-- The sheaf obtained by externally tensoring the coefficient sheaves. -/
def foldBox (X : Over (Spec (.of k))) : {n : ℕ} → (Fin n → X.left.Modules) →
    (foldProduct X n).left.Modules
  | 0, _ => SheafOfModules.unit (Spec (.of k)).ringCatSheaf
  | n+1, F => externalTensorProduct X.hom (foldProduct X n).hom (F 0)
      (foldBox X (fun i => F i.succ))

/-- The external product of a family of morphisms. -/
def foldMap (X : Over (Spec (.of k))) : {n : ℕ} → {F G : Fin n → X.left.Modules} →
    (∀ i, F i ⟶ G i) → (foldBox X F ⟶ foldBox X G)
  | 0, _, _, _ => 𝟙 _
  | n+1, _, _, f => boxHom X.hom (foldProduct X n).hom (f 0) (foldMap X (fun i => f i.succ))

/-- Prepending an axis is the categorical product in the slice over the field. -/
def foldProductSuccIso (X : Over (Spec (.of k))) (n : ℕ) :
    foldProduct X (n+1) ≅ X ⨯ foldProduct X n :=
  Over.isoMk (Over.prodLeftIsoPullback X (foldProduct X n)).symm (by
    change (Over.prodLeftIsoPullback X (foldProduct X n)).inv ≫ (X ⨯ foldProduct X n).hom =
      pullback.fst X.hom (foldProduct X n).hom ≫ X.hom
    rw [← Over.w (prod.fst : X ⨯ foldProduct X n ⟶ X), Over.prodLeftIsoPullback_inv_fst_assoc])

/-- External products of separated schemes over the ground field are separated. -/
theorem foldProduct_isSeparated (X : Over (Spec (.of k))) [IsSeparated X.hom] (n : ℕ) :
    IsSeparated (foldProduct X n).hom := by
  induction n with
  | zero => change IsSeparated (𝟙 (Spec (.of k))); infer_instance
  | succ n ih =>
    let : IsSeparated (foldProduct X n).hom := ih
    change IsSeparated (pullback.fst X.hom (foldProduct X n).hom ≫ X.hom)
    infer_instance

/-- The iterated product is separated whenever its factor is separated over `k`. -/
theorem foldProduct_left_isSeparated (X : Over (Spec (.of k))) [IsSeparated X.hom] (n : ℕ) :
    (foldProduct X n).left.IsSeparated := by
  constructor
  let : IsSeparated (foldProduct X n).hom := foldProduct_isSeparated X n
  rw [← terminal.comp_from (foldProduct X n).hom]
  infer_instance

/-- The projection onto each projective factor of the product. -/
def foldProjection (X : Over (Spec (.of k))) : {n : ℕ} → Fin n →
    ((foldProduct X n).left ⟶ X.left)
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (pullback.fst X.hom (foldProduct X n).hom)
    (fun j => pullback.snd X.hom (foldProduct X n).hom ≫ foldProjection X j) i

/-- The factor projection is a morphism over the ground field. -/
theorem foldProjection_over (X : Over (Spec (.of k))) (n : ℕ) (i : Fin n) :
    foldProjection X i ≫ X.hom = (foldProduct X n).hom := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (pullback.snd X.hom (foldProduct X n).hom ≫ foldProjection X j) ≫ X.hom =
        pullback.fst X.hom (foldProduct X n).hom ≫ X.hom
      rw [Category.assoc, ih, pullback.condition]

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.foldBox
#print axioms SemaevGeometry.StacksProduct.foldMap
#print axioms SemaevGeometry.StacksProduct.foldProductSuccIso
#print axioms SemaevGeometry.StacksProduct.foldProduct_isSeparated

#print axioms SemaevGeometry.StacksProduct.foldProduct_left_isSeparated
#print axioms SemaevGeometry.StacksProduct.foldProjection_over
