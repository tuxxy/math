module

public import SemaevStacksFoldBox
public import SemaevStacksBoxMonoidal

/-! Tensor comparison for finite external products. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable {K : Type u} [Field K]

attribute [local instance] strictModules

/-- Tensor comparison for a binary external product followed by specified
isomorphisms on its two factors. -/
def boxTensorIsoOfFactorIso {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {F G H : X.Modules} {J L N : Y.Modules} (first : F ⊗ G ≅ H) (second : J ⊗ L ≅ N) :
    ((boxFunctor f g).obj (F, J) ⊗ (boxFunctor f g).obj (G, L)) ≅
      (boxFunctor f g).obj (H, N) :=
  boxTensorIso f g (F, J) (G, L) ≪≫ (boxFunctor f g).mapIso (Iso.prod first second)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Comparison for pointwise tensoring two families of coefficient sheaves.
Its binary step uses the same tensorator as multiplication by a product section. -/
def foldBoxTensorIso (X : Over (Spec (.of K))) : {n : ℕ} →
    {F G H : Fin n → X.left.Modules} →
    (∀ i, letI : MonoidalCategory X.left.Modules := strictModules X.left;
          F i ⊗ G i ≅ H i) →
      (letI : MonoidalCategory (foldProduct X n).left.Modules :=
        strictModules (foldProduct X n).left;
       (foldBox X F ⊗ foldBox X G) ≅ foldBox X H)
  | 0, _, _, _, _ => ρ_ (𝟙_ (foldProduct X 0).left.Modules)
  | n + 1, F, G, H, factor =>
    let Y := foldProduct X n
    let Ft := foldBox X (fun i => F i.succ)
    let Gt := foldBox X (fun i => G i.succ)
    let Ht := foldBox X (fun i => H i.succ)
    letI : MonoidalCategory Y.left.Modules := strictModules Y.left
    have tail : Ft ⊗ Gt ≅ Ht :=
      foldBoxTensorIso X (n := n) (F := fun i => F i.succ)
        (G := fun i => G i.succ) (H := fun i => H i.succ) (fun i => factor i.succ)
    boxTensorIsoOfFactorIso X.hom Y.hom (factor 0) tail

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.foldBoxTensorIso
