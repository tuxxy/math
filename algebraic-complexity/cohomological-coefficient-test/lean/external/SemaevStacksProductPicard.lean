module

public import SemaevStacksAffinePicard
public import SemaevStacksPowerFold

/-!
# Picard class of the exterior tensor product on the scheme product

A sum of classes pulled from the coordinate factors is represented by the
iterated external tensor product used in Künneth.
-/

public noncomputable section

namespace SemaevGeometry.StacksPicardDiagonal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open SemaevGeometry.StacksProduct SemaevGeometry.SchemeFibre
open Stacks.SheafOfModules (picardClass pullbackPicardClass schemeTensor)

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Pullback preserves invertibility of a coefficient bundle. -/
theorem isInvertible_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L) :
    Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf ((Scheme.Modules.pullback f).obj L) := by
  let _ := hL
  exact Stacks.RingedSpace.modulePullback_isInvertible f.toLRSHom.toShHom L

set_option backward.isDefEq.respectTransparency false in
/-- The Picard pullback represents the pullback of the actual bundle. -/
theorem picardClass_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L) :
    picardClass X.presheaf X.ringCatIsSheaf ((Scheme.Modules.pullback f).obj L)
        (isInvertible_pullback f L hL) =
      Stacks.Picard.schemePullbackClassHom f (picardClass Y.presheaf Y.ringCatIsSheaf L hL) :=
  (Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass f L hL
    (isInvertible_pullback f L hL)).symm.trans
    (schemePullbackClass_of_bundle f L hL).symm

/-- External tensor products of invertible sheaves are invertible. -/
theorem isInvertible_externalTensorProduct {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (F : X.Modules) (G : Y.Modules)
    (hF : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf F)
    (hG : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf G) :
    Stacks.SheafOfModules.IsInvertible (pullback f g).presheaf (pullback f g).ringCatIsSheaf
      (externalTensorProduct f g F G) :=
  Stacks.SheafOfModules.isInvertible_schemeTensor _ _ _
    (isInvertible_pullback (pullback.fst f g) F hF)
    (isInvertible_pullback (pullback.snd f g) G hG)

/-- The class of the external tensor product is the sum of the two pullback classes. -/
theorem picardClass_externalTensorProduct {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (F : X.Modules) (G : Y.Modules)
    (hF : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf F)
    (hG : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf G) :
    picardClass (pullback f g).presheaf (pullback f g).ringCatIsSheaf (externalTensorProduct f g F G)
      (isInvertible_externalTensorProduct f g F G hF hG) =
      Stacks.Picard.schemePullbackClassHom (pullback.fst f g)
          (picardClass X.presheaf X.ringCatIsSheaf F hF) +
        Stacks.Picard.schemePullbackClassHom (pullback.snd f g)
          (picardClass Y.presheaf Y.ringCatIsSheaf G hG) :=
  (Stacks.SheafOfModules.picardClass_schemeTensor _ _ _
      (isInvertible_pullback (pullback.fst f g) F hF)
      (isInvertible_pullback (pullback.snd f g) G hG)).trans
    (congrArg₂ (· + ·)
      (schemePullbackClass_of_bundle (pullback.fst f g) F hF).symm
      (schemePullbackClass_of_bundle (pullback.snd f g) G hG).symm)

variable {K : Type u} [Field K] (X : Over (Spec (CommRingCat.of K)))

/-- Invertibility of the finite exterior tensor product. -/
theorem isInvertible_foldBox (n : ℕ) (F : Fin n → X.left.Modules)
    (hF : ∀ i, Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatIsSheaf (F i)) :
    Stacks.SheafOfModules.IsInvertible (foldProduct X n).left.presheaf
      (foldProduct X n).left.ringCatIsSheaf (foldBox X F) := by
  induction n with
  | zero => exact Stacks.SheafOfModules.isInvertible_unit _ _
  | succ n ih =>
    exact isInvertible_externalTensorProduct X.hom (foldProduct X n).hom (F 0)
      (foldBox X fun i => F i.succ) (hF 0) (ih _ fun i => hF i.succ)

set_option backward.isDefEq.respectTransparency false in
/-- The class on the folded product is the sum of the classes pulled back from its factors. -/
theorem picardClass_foldBox (n : ℕ) (F : Fin n → X.left.Modules)
    (hF : ∀ i, Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatIsSheaf (F i)) :
    picardClass (foldProduct X n).left.presheaf (foldProduct X n).left.ringCatIsSheaf (foldBox X F)
      (isInvertible_foldBox X n F hF) =
      ∑ i, Stacks.Picard.schemePullbackClassHom (foldProjection X i)
        (picardClass X.left.presheaf X.left.ringCatIsSheaf (F i) (hF i)) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).2 ⟨Iso.refl _⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    let E := foldBox X (fun j => F j.succ)
    let hE := isInvertible_foldBox X n (fun j => F j.succ) (fun j => hF j.succ)
    let g := (foldProduct X n).hom
    calc
      _ = Stacks.Picard.schemePullbackClassHom (pullback.fst X.hom g)
            (picardClass X.left.presheaf X.left.ringCatIsSheaf (F 0) (hF 0)) +
          Stacks.Picard.schemePullbackClassHom (pullback.snd X.hom g)
            (picardClass (foldProduct X n).left.presheaf (foldProduct X n).left.ringCatIsSheaf E hE) :=
        picardClass_externalTensorProduct X.hom g (F 0) E (hF 0) hE
      _ = _ := by
        congr 1
        rw [ih (fun j => F j.succ) (fun j => hF j.succ), map_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact Stacks.Picard.schemePullbackClass_comp _ _ _

/-- The comparison isomorphism carries that class to the sum of coordinate pullbacks on the
power used by the diagonalizing matrix map. -/
theorem powerFold_picardClass (n : ℕ) (F : Fin n → X.left.Modules)
    (hF : ∀ i, Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatIsSheaf (F i)) :
    Stacks.Picard.schemePullbackClassHom (powerIsoFold X n).hom.left
      (picardClass (foldProduct X n).left.presheaf (foldProduct X n).left.ringCatIsSheaf (foldBox X F)
        (isInvertible_foldBox X n F hF)) =
      ∑ i, Stacks.Picard.schemePullbackClassHom (Pi.π (fun _ : Fin n => X) i).left
        (picardClass X.left.presheaf X.left.ringCatIsSheaf (F i) (hF i)) := by
  rw [picardClass_foldBox X n F hF, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (Stacks.Picard.schemePullbackClass_comp _ _ _).trans
    (congrArg (fun g => Stacks.Picard.schemePullbackClass g _) (powerIsoFold_left_projection X n i))

set_option backward.isDefEq.respectTransparency false in
/-- Pulling an exterior product back along a power map pulls back each of its factor classes. -/
theorem powerFold_pullback_picardClass {Y : Over (Spec (.of K))} (f : X ⟶ Y) (n : ℕ)
    (F : Fin n → Y.left.Modules)
    (hF : ∀ i, Stacks.SheafOfModules.IsInvertible Y.left.presheaf Y.left.ringCatIsSheaf (F i)) :
    pullbackPicardClass
      (CategoryTheory.Limits.Pi.map (fun _ : Fin n => f) ≫ (powerIsoFold Y n).hom).left
      (foldBox Y F) (isInvertible_foldBox Y n F hF) =
    ∑ i, Stacks.Picard.schemePullbackClassHom (Pi.π (fun _ : Fin n => X) i).left
      (pullbackPicardClass f.left (F i) (hF i)) := by
  let g := (CategoryTheory.Limits.Pi.map (fun _ : Fin n => f)).left
  let e := (powerIsoFold Y n).hom.left
  let hL := isInvertible_foldBox Y n F hF
  have box : pullbackPicardClass e (foldBox Y F) hL =
      ∑ i, Stacks.Picard.schemePullbackClassHom (Pi.π (fun _ : Fin n => Y) i).left
        (picardClass Y.left.presheaf Y.left.ringCatIsSheaf (F i) (hF i)) :=
    (schemePullbackClass_of_bundle e (foldBox Y F) hL).symm.trans (powerFold_picardClass Y n F hF)
  calc
    _ = Stacks.Picard.schemePullbackClassHom g (pullbackPicardClass e (foldBox Y F) hL) :=
      (schemePullbackClassHom_pullbackPicardClass g e (foldBox Y F) hL).symm
    _ = _ := by
      rw [box, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      let x := Pi.π (fun _ : Fin n => X) i
      let y := Pi.π (fun _ : Fin n => Y) i
      have projection : g ≫ y.left = x.left ≫ f.left :=
        congrArg (fun h => Over.Hom.left h) (CategoryTheory.Limits.Pi.map_π (fun _ : Fin n => f) i)
      calc
        _ = Stacks.Picard.schemePullbackClassHom g (pullbackPicardClass y.left (F i) (hF i)) :=
          congrArg (Stacks.Picard.schemePullbackClassHom g) (schemePullbackClass_of_bundle y.left (F i) (hF i))
        _ = pullbackPicardClass (g ≫ y.left) (F i) (hF i) :=
          schemePullbackClassHom_pullbackPicardClass g y.left (F i) (hF i)
        _ = pullbackPicardClass (x.left ≫ f.left) (F i) (hF i) :=
          congrArg (fun u => pullbackPicardClass u (F i) (hF i)) projection
        _ = _ := (schemePullbackClassHom_pullbackPicardClass x.left f.left (F i) (hF i)).symm

/-- A represented sum of coordinate pullback classes gives an actual external tensor
factorization of the line bundle after identifying the two presentations of the product. -/
theorem nonempty_iso_pullback_foldBox_of_class_eq (n : ℕ)
    (L : (power X n).left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible (power X n).left.presheaf
      (power X n).left.ringCatIsSheaf L) (classes : Fin n → SchemePic X.left)
    (equal : picardClass (power X n).left.presheaf (power X n).left.ringCatIsSheaf L hL =
      ∑ i, Stacks.Picard.schemePullbackClassHom (Pi.π (fun _ : Fin n => X) i).left (classes i)) :
    Nonempty (L ≅ (Scheme.Modules.pullback (powerIsoFold X n).hom.left).obj
      (foldBox X (fun i => (Stacks.Picard.picardRepresentative X.left.toRingedSpace (classes i)).obj))) := by
  let rep (i : Fin n) := Stacks.Picard.picardRepresentative X.left.toRingedSpace (classes i)
  let F (i : Fin n) : X.left.Modules := (rep i).obj
  have invertible (i : Fin n) : Stacks.SheafOfModules.IsInvertible
      X.left.presheaf X.left.ringCatIsSheaf (F i) := (rep i).property
  let e := (powerIsoFold X n).hom.left
  let R := foldBox X F
  let hR := isInvertible_foldBox X n F invertible
  let hPull := isInvertible_pullback e R hR
  refine (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hL hPull).mp ?_
  calc
    _ = ∑ i, Stacks.Picard.schemePullbackClassHom (Pi.π (fun _ : Fin n => X) i).left (classes i) := equal
    _ = Stacks.Picard.schemePullbackClassHom e
        (picardClass (foldProduct X n).left.presheaf (foldProduct X n).left.ringCatIsSheaf R hR) := by
      rw [powerFold_picardClass X n F invertible]
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg _ (Stacks.Picard.classOf_picardRepresentative X.left.toRingedSpace (classes i)).symm
    _ = _ := schemePullbackClass_of_bundle e R hR

end SemaevGeometry.StacksPicardDiagonal

#print axioms SemaevGeometry.StacksPicardDiagonal.picardClass_externalTensorProduct
#print axioms SemaevGeometry.StacksPicardDiagonal.isInvertible_foldBox

#print axioms SemaevGeometry.StacksPicardDiagonal.powerFold_picardClass
#print axioms SemaevGeometry.StacksPicardDiagonal.powerFold_pullback_picardClass

#print axioms SemaevGeometry.StacksPicardDiagonal.nonempty_iso_pullback_foldBox_of_class_eq
