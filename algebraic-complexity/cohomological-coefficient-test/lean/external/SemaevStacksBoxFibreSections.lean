module

public import StacksFrontier.AlgebraicGeometry.ExternalTensorPullback.ComparisonSections
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.TildeTensorSections
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization

/-! Pulling pure external-product sections back to a rational point. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Tag01VSPullbackTensor AlgebraicGeometry.TildeTensor
open Stacks.SheafOfModules.TensorStalkRingedSpace
open scoped TensorProduct

public noncomputable section

universe u

namespace SemaevGeometry.StacksProduct

variable {K : Type u} [Field K]
local notation "Y₀" => Spec (CommRingCat.of K)

set_option backward.isDefEq.respectTransparency false in
/-- At a rational point of the fibre product, the pullback of a pure section identifies
with the tensor of the two pulled-back factor sections. -/
theorem pullbackLift_externalTensorSection_eq_gammaTmulG {X Y S : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (j : Y₀ ⟶ X) (j' : Y₀ ⟶ Y) (h : j ≫ f = j' ≫ g)
    (F : X.Modules) (G : Y.Modules) (x : Γ(F, ⊤)) (y : Γ(G, ⊤)) :
    (pullbackLift_externalTensorProductIso f g j j' h F G).hom.app ⊤
        (pullbackGlobalSections (pullback.lift j j' h) (externalTensorProduct f g F G)
          (externalTensorSection f g F G x y ⊤ (by simp) (by simp))) =
      gammaTmulG (R := .of K) ((Scheme.Modules.pullback j).obj F)
        ((Scheme.Modules.pullback j').obj G) (pullbackGlobalSections j F x) (pullbackGlobalSections j' G y) := by
  let p := pullback.lift j j' h
  let X₁ := (Scheme.Modules.pullback j).obj F
  let Y₁ := (Scheme.Modules.pullback j').obj G
  let A := externalTensorProduct f g F G
  let C := pullbackLift_externalTensorProductIso f g j j' h F G
  let t := externalTensorSection f g F G x y ⊤ (by simp) (by simp)
  let hp : (⊤ : (Y₀).Opens) ≤ p ⁻¹ᵁ (⊤ : (pullback f g).Opens) := by simp
  let hj : p ⁻¹ᵁ (⊤ : (pullback f g).Opens) ≤ j ⁻¹ᵁ (⊤ : X.Opens) := by simp
  let hj' : p ⁻¹ᵁ (⊤ : (pullback f g).Opens) ≤ j' ⁻¹ᵁ (⊤ : Y.Opens) := by simp
  have step₁ := homApp_presheaf_map C.hom (homOfLE hp) (modulesPullbackUnit p A ⊤ t)
  have step₂ := pullbackLift_externalTensorProductIso_hom_externalTensorSection f g j j' h F G x y ⊤
    (by simp) (by simp) hj hj'
  have step₃ := toTensorSheafSection_presheaf_map X₁ Y₁ (homOfLE hp)
    (X₁.presheaf.map (homOfLE hj).op (modulesPullbackUnit j F ⊤ x))
    (Y₁.presheaf.map (homOfLE hj').op (modulesPullbackUnit j' G ⊤ y))
  have step₄ := presheaf_map_map X₁ (homOfLE hj) (homOfLE hp)
    (homOfLE (show (⊤ : (Y₀).Opens) ≤ j ⁻¹ᵁ (⊤ : X.Opens) by simp)) (modulesPullbackUnit j F ⊤ x)
  have step₅ := presheaf_map_map Y₁ (homOfLE hj') (homOfLE hp)
    (homOfLE (show (⊤ : (Y₀).Opens) ≤ j' ⁻¹ᵁ (⊤ : Y.Opens) by simp)) (modulesPullbackUnit j' G ⊤ y)
  refine step₁.trans ((congrArg (fun z => (modTensor X₁ Y₁).presheaf.map (homOfLE hp).op z)
    step₂).trans (step₃.trans ?_))
  exact congrArg₂ (gammaTmulG (R := .of K) X₁ Y₁) step₄ step₅

/-- Sections of the rational fibre with the coefficient-field action. -/
abbrev fibreSections (F : (Y₀).Modules) : ModuleCat K :=
  (moduleSpecΓFunctor (R := CommRingCat.of K)).obj F

local notation:100 "Sec" F:arg => (fibreSections (K := K) F)

private def fibreTensorEquiv (F G : (Y₀).Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] :
    TensorProduct K (Sec F) (Sec G) ≃ₗ[K] Sec (modTensor F G) :=
  gammaTensorEquiv (R := CommRingCat.of K) F G

private theorem fibreTensorEquiv_tmul (F G : (Y₀).Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent] (s : Sec F) (t : Sec G) :
    fibreTensorEquiv F G (s ⊗ₜ[K] t) = gammaTmulG (R := .of K) F G s t :=
  gammaTensorEquiv_tmul (R := .of K) F G s t

set_option backward.isDefEq.respectTransparency false in
/-- Normalized coordinates of two factors give a coordinate on their external product. -/
def boxFibreCoordinate {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (j : Y₀ ⟶ X) (j' : Y₀ ⟶ Y) (h : j ≫ f = j' ≫ g)
    (F : X.Modules) (G : Y.Modules) [((Scheme.Modules.pullback j).obj F).IsQuasicoherent]
    [((Scheme.Modules.pullback j').obj G).IsQuasicoherent]
    (e : Sec ((Scheme.Modules.pullback j).obj F) ≃ₗ[K] K)
    (e' : Sec ((Scheme.Modules.pullback j').obj G) ≃ₗ[K] K) :
    Sec ((Scheme.Modules.pullback (pullback.lift j j' h)).obj (externalTensorProduct f g F G))
      ≃ₗ[K] K :=
  let p := (moduleSpecΓFunctor (R := CommRingCat.of K)).mapIso
    (pullbackLift_externalTensorProductIso f g j j' h F G)
  p.toLinearEquiv ≪≫ₗ (fibreTensorEquiv (K := K)
    ((Scheme.Modules.pullback j).obj F) ((Scheme.Modules.pullback j').obj G)).symm ≪≫ₗ
    TensorProduct.congr e e' ≪≫ₗ TensorProduct.lid K K

set_option backward.isDefEq.respectTransparency false in
theorem boxFibreCoordinate_pure {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (j : Y₀ ⟶ X) (j' : Y₀ ⟶ Y) (h : j ≫ f = j' ≫ g)
    (F : X.Modules) (G : Y.Modules) [((Scheme.Modules.pullback j).obj F).IsQuasicoherent]
    [((Scheme.Modules.pullback j').obj G).IsQuasicoherent]
    (e : Sec ((Scheme.Modules.pullback j).obj F) ≃ₗ[K] K)
    (e' : Sec ((Scheme.Modules.pullback j').obj G) ≃ₗ[K] K)
    (x : Γ(F, ⊤)) (y : Γ(G, ⊤)) :
    boxFibreCoordinate f g j j' h F G e e'
      (pullbackGlobalSections (pullback.lift j j' h) (externalTensorProduct f g F G)
        (externalTensorSection f g F G x y ⊤ (by simp) (by simp))) =
      e (pullbackGlobalSections j F x) * e' (pullbackGlobalSections j' G y) := by
  let p := pullback.lift j j' h
  let X₁ := (Scheme.Modules.pullback j).obj F
  let Y₁ := (Scheme.Modules.pullback j').obj G
  let A := externalTensorProduct f g F G
  let C := pullbackLift_externalTensorProductIso f g j j' h F G
  let t := externalTensorSection f g F G x y ⊤ (by simp) (by simp)
  have h₀ := pullbackLift_externalTensorSection_eq_gammaTmulG f g j j' h F G x y
  change (TensorProduct.lid K K) ((TensorProduct.congr e e')
    ((fibreTensorEquiv (K := K) X₁ Y₁).symm (C.hom.app ⊤ (pullbackGlobalSections p A t)))) = _
  rw [h₀, ← fibreTensorEquiv_tmul, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
    TensorProduct.lid_tmul, smul_eq_mul]

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.pullbackLift_externalTensorSection_eq_gammaTmulG
#print axioms SemaevGeometry.StacksProduct.boxFibreCoordinate_pure
