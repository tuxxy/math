module

public import SemaevStacksFoldBox

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Tag01VSPullbackTensor

@[expose] public noncomputable section

universe u

namespace SemaevGeometry.StacksProduct

variable {K : Type u} [Field K]
local notation "Ground" => Spec (CommRingCat.of K)
local notation "GroundPoint" => Over.mk (𝟙 Ground)

set_option backward.isDefEq.respectTransparency false in
/-- The point of an iterated product with the listed factor coordinates. -/
def foldRationalPoint (X : Over Ground) {n : ℕ} (j : Fin n → (GroundPoint ⟶ X)) :
    GroundPoint ⟶ foldProduct X n :=
  match n, j with
  | 0, _ => 𝟙 _
  | m+1, j =>
    let tail := foldRationalPoint X (fun i => j i.succ)
    Over.homMk (pullback.lift (j 0).left tail.left ((Over.w (j 0)).trans (Over.w tail).symm)) (by
      change pullback.lift _ _ _ ≫ pullback.fst X.hom (foldProduct X m).hom ≫ X.hom = _
      rw [pullback.lift_fst_assoc]
      exact Over.w (j 0))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem foldRationalPoint_projection (X : Over Ground) {n : ℕ}
    (j : Fin n → (GroundPoint ⟶ X)) (i : Fin n) :
    (foldRationalPoint X j).left ≫ foldProjection X i = (j i).left := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · exact pullback.lift_fst _ _ _
    · change pullback.lift _ _ _ ≫
        pullback.snd X.hom (foldProduct X n).hom ≫ foldProjection X i = _
      rw [pullback.lift_snd_assoc]
      exact ih (fun i => j i.succ) i

set_option backward.isDefEq.respectTransparency false in
/-- Two rational points of the product agree if their factor coordinates agree. -/
theorem foldRationalPoint_ext (X : Over Ground) {n : ℕ}
    {a b : GroundPoint ⟶ foldProduct X n}
    (h : ∀ i, a.left ≫ foldProjection X i = b.left ≫ foldProjection X i) : a = b := by
  induction n with
  | zero =>
    apply Over.OverMorphism.ext
    have ha : a.left = 𝟙 Ground := by simpa [foldProduct] using Over.w a
    have hb : b.left = 𝟙 Ground := by simpa [foldProduct] using Over.w b
    exact ha.trans hb.symm
  | succ n ih =>
    let leftProj := pullback.fst X.hom (foldProduct X n).hom
    let rightProj := pullback.snd X.hom (foldProduct X n).hom
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact h 0
    · let a' : GroundPoint ⟶ foldProduct X n := Over.homMk (a.left ≫ rightProj) (by
        rw [Category.assoc, ← pullback.condition]; exact Over.w a)
      let b' : GroundPoint ⟶ foldProduct X n := Over.homMk (b.left ≫ rightProj) (by
        rw [Category.assoc, ← pullback.condition]; exact Over.w b)
      exact congrArg (fun q : GroundPoint ⟶ foldProduct X n => q.left) (ih (a := a') (b := b')
        (fun i => by
          change (a.left ≫ rightProj) ≫ foldProjection X i = (b.left ≫ rightProj) ≫ foldProjection X i
          rw [Category.assoc, Category.assoc]
          exact h i.succ))

set_option backward.isDefEq.respectTransparency false in
/-- The pure section of a product coefficient sheaf. -/
def foldSection (X : Over Ground) {n : ℕ} (F : Fin n → X.left.Modules)
    (s : ∀ i, Γ(F i, ⊤)) : Γ(foldBox X F, ⊤) :=
  match n, F, s with
  | 0, _, _ => (1 : Γ(Ground, ⊤))
  | m+1, F, s => externalTensorSection X.hom (foldProduct X m).hom (F 0)
    (foldBox X (fun i => F i.succ)) (s 0)
    (foldSection X (fun i => F i.succ) (fun i => s i.succ)) ⊤ (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Applying a product morphism to a pure section applies its factor morphisms. -/
theorem foldMap_app_foldSection (X : Over Ground) {n : ℕ} {F G : Fin n → X.left.Modules}
    (f : ∀ i, F i ⟶ G i) (s : ∀ i, Γ(F i, ⊤)) :
    (foldMap X f).app ⊤ (foldSection X F s) =
      foldSection X G (fun i => (f i).app ⊤ (s i)) := by
  induction n with
  | zero =>
    simp [foldMap, foldSection]
    rfl
  | succ n ih =>
    simp only [foldMap, foldSection]
    refine (boxHom_externalTensorSection X.hom (foldProduct X n).hom
      (f 0) (foldMap X (fun i => f i.succ)) (s 0)
      (foldSection X (fun i => F i.succ) (fun i => s i.succ)) ⊤ (by simp) (by simp)).trans ?_
    exact congrArg (fun t => externalTensorSection X.hom (foldProduct X n).hom (G 0)
      (foldBox X (fun i => G i.succ)) ((f 0).app ⊤ (s 0)) t ⊤ (by simp) (by simp))
      (ih (fun i => f i.succ) (fun i => s i.succ))

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.foldRationalPoint_projection
#print axioms SemaevGeometry.StacksProduct.foldRationalPoint_ext
#print axioms SemaevGeometry.StacksProduct.foldMap_app_foldSection
