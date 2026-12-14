module

public import SemaevStacksFoldTensorIso

/-! Section multiplication on a finite external product. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace SemaevGeometry.StacksProduct

variable {K : Type u} [Field K]

attribute [local instance] strictModules

set_option backward.isDefEq.respectTransparency false in
/-- The pure external product of a family of sections as a map out of the structure sheaf. -/
def foldSectionHom (X : Over (Spec (.of K))) : {n : ℕ} → {F : Fin n → X.left.Modules} →
    (∀ i, 𝟙_ X.left.Modules ⟶ F i) → (𝟙_ (foldProduct X n).left.Modules ⟶ foldBox X F)
  | 0, _, _ => 𝟙 _
  | n+1, _, s => boxSectionHom X.hom (foldProduct X n).hom (s 0)
      (foldSectionHom X (fun i => s i.succ))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem boxHom_comp {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {A B C : X.Modules} {D E F : Y.Modules}
    (a : A ⟶ B) (a' : B ⟶ C) (b : D ⟶ E) (b' : E ⟶ F) :
    boxHom f g (a ≫ a') (b ≫ b') = boxHom f g a b ≫ boxHom f g a' b' := by
  let H : (X.Modules × Y.Modules) ⥤ (pullback f g).Modules := boxFunctor f g
  let first : (A,D) ⟶ (B,E) := (a,b)
  let second : (B,E) ⟶ (C,F) := (a',b')
  have h₁ : H.map (first ≫ second) = boxHom f g (a ≫ a') (b ≫ b') :=
    boxFunctor_map f g (a ≫ a') (b ≫ b')
  have h₂ : H.map first = boxHom f g a b := boxFunctor_map f g a b
  have h₃ : H.map second = boxHom f g a' b' := boxFunctor_map f g a' b'
  exact h₁.symm.trans ((H.map_comp first second).trans (congrArg₂ CategoryStruct.comp h₂ h₃))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem boxHom_factorMultiplication {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {F G H : X.Modules} {J L N : Y.Modules} (first : F ⊗ G ≅ H) (second : J ⊗ L ≅ N)
    (s : 𝟙_ X.Modules ⟶ G) (t : 𝟙_ Y.Modules ⟶ L) :
    boxHom f g (sectionMultiply F s ≫ first.hom) (sectionMultiply J t ≫ second.hom) =
      sectionMultiply ((boxFunctor f g).obj (F,J)) (boxSectionHom f g s t) ≫
        (boxTensorIsoOfFactorIso f g first second).hom := by
  rw [boxHom_comp, boxHom_sectionMultiply f g F J s t]
  simp only [boxTensorIsoOfFactorIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom,
    Category.assoc, boxFunctor_map]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The external product of factor multiplication maps is multiplication by the pure section. -/
theorem foldMap_sectionMultiply (X : Over (Spec (.of K))) {n : ℕ}
    {F G H : Fin n → X.left.Modules} (factor : ∀ i, F i ⊗ G i ≅ H i)
    (s : ∀ i, 𝟙_ X.left.Modules ⟶ G i) :
    foldMap X (fun i => sectionMultiply (F i) (s i) ≫ (factor i).hom) =
      sectionMultiply (foldBox X F) (foldSectionHom X s) ≫ (foldBoxTensorIso X factor).hom := by
  induction n with
  | zero =>
    simp [foldMap, foldBox, foldSectionHom, foldBoxTensorIso, sectionMultiply]
    exact (ρ_ (𝟙_ (foldProduct X 0).left.Modules)).inv_hom_id.symm
  | succ n ih =>
    let Y := foldProduct X n
    let Ft := foldBox X (fun i => F i.succ)
    let t := foldSectionHom X (fun i => s i.succ)
    let T := foldBoxTensorIso X (fun i => factor i.succ)
    change boxHom X.hom Y.hom (sectionMultiply (F 0) (s 0) ≫ (factor 0).hom)
        (foldMap X (fun i => sectionMultiply (F i.succ) (s i.succ) ≫ (factor i.succ).hom)) =
      sectionMultiply ((boxFunctor X.hom Y.hom).obj (F 0, Ft))
        (boxSectionHom X.hom Y.hom (s 0) t) ≫
        (boxTensorIsoOfFactorIso X.hom Y.hom (factor 0) T).hom
    rw [ih (fun i => factor i.succ) (fun i => s i.succ)]
    exact boxHom_factorMultiplication X.hom Y.hom (factor 0) T (s 0) t

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.foldMap_sectionMultiply
