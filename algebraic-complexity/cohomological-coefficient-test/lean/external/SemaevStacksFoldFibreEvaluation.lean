module

public import SemaevStacksBoxFibreSections
public import SemaevStacksFoldRationalSection
public import SemaevStacksProjectivePointSections
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.ExternalTensorProductQuasicoherent
public import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.Basic

/-! Evaluation of finite external products at a rational point. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

variable {K : Type u} [Field K]

local notation "Ground" => Spec (CommRingCat.of K)
local notation "GroundPoint" => Over.mk (𝟙 Ground)

local notation:100 "Sec" F:arg => (fibreSections (K := K) F)

set_option backward.isDefEq.respectTransparency false in
private theorem foldBox_isQuasicoherent (X : Over Ground) {n : ℕ} (F : Fin n → X.left.Modules)
    (hF : ∀ i, (F i).IsQuasicoherent) : (foldBox X F).IsQuasicoherent := by
  induction n with
  | zero =>
    exact Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit Ground
  | succ n ih =>
    let _ := hF 0
    let _ := ih (fun i => F i.succ) (fun i => hF i.succ)
    exact isQuasicoherent_externalTensorProduct X.hom (foldProduct X n).hom (F 0)
      (foldBox X (fun i => F i.succ))

open SemaevGeometry.StacksP1 (rationalFibreScalar)

set_option backward.isDefEq.respectTransparency false in
private def foldEmptyScalar :
    Sec ((Scheme.Modules.pullback (𝟙 Ground)).obj (SheafOfModules.unit (Ground).ringCatSheaf)) ≃ₗ[K] K :=
  rationalFibreScalar _ (pullbackIdSectionsEquiv (SheafOfModules.unit (Ground).ringCatSheaf) ⊤)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem foldEmptyScalar_one :
    foldEmptyScalar (pullbackGlobalSections (𝟙 Ground) (SheafOfModules.unit (Ground).ringCatSheaf)
      (1 : Γ(Ground,⊤))) = (1 : K) := by
  let L : (Ground).Modules := SheafOfModules.unit (Ground).ringCatSheaf
  let h : (⊤ : (Ground).Opens) ≤ (𝟙 Ground) ⁻¹ᵁ ⊤ := by simp
  let one : Γ(L,⊤) := (1 : Γ(Ground,⊤))
  change (Scheme.ΓSpecIso (.of K)).hom.hom
    (pullbackIdSectionsEquiv L ⊤ (pullbackGlobalSections (𝟙 Ground) L one)) = 1
  rw [pullbackGlobalSections_eq_pullbackSection _ L h,
    pullbackIdSectionsEquiv_pullbackSection L ⊤ ⊤ h le_rfl]
  have identity : L.presheaf.map (homOfLE (le_rfl : (⊤ : (Ground).Opens) ≤ ⊤)).op one = one := by
    let V := op (⊤ : (Ground).Opens)
    have w : (homOfLE (le_rfl : (⊤ : (Ground).Opens) ≤ ⊤)).op = 𝟙 V := Subsingleton.elim _ _
    have hid : L.presheaf.map (𝟙 V) = 𝟙 _ := CategoryTheory.Functor.map_id L.presheaf V
    exact (congrArg (fun i : V ⟶ V => L.presheaf.map i one) w).trans
      ((ConcreteCategory.congr_hom hid one).trans rfl)
  exact (congrArg (Scheme.ΓSpecIso (.of K)).hom.hom identity).trans
    (map_one (Scheme.ΓSpecIso (.of K)).hom.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Use the normalized factor frames to read the inverse image of a product line bundle. -/
def foldFibreScalar (X : Over Ground) {n : ℕ} (F : Fin n → X.left.Modules)
    (hF : ∀ i, (F i).IsQuasicoherent) (j : Fin n → (GroundPoint ⟶ X))
    (e : ∀ i, Sec ((Scheme.Modules.pullback (j i).left).obj (F i)) ≃ₗ[K] K) :
    Sec ((Scheme.Modules.pullback (foldRationalPoint X j).left).obj (foldBox X F)) ≃ₗ[K] K :=
  match n, F, hF, j, e with
  | 0, _, _, _, _ => foldEmptyScalar
  | m+1, F, hF, j, e =>
    let j' := foldRationalPoint X (fun i => j i.succ)
    let G := foldBox X (fun i => F i.succ)
    let _ := hF 0
    let _ := foldBox_isQuasicoherent X (fun i => F i.succ) (fun i => hF i.succ)
    let _ := Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback (j 0).left (F 0)
    let _ := Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback j'.left G
    boxFibreCoordinate X.hom (foldProduct X m).hom (j 0).left j'.left
      ((Over.w (j 0)).trans (Over.w j').symm) (F 0) G (e 0)
      (foldFibreScalar X (fun i => F i.succ) (fun i => hF i.succ) (fun i => j i.succ) (fun i => e i.succ))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem foldFibreScalar_pure (X : Over Ground) {n : ℕ} (F : Fin n → X.left.Modules)
    (hF : ∀ i, (F i).IsQuasicoherent) (j : Fin n → (GroundPoint ⟶ X))
    (e : ∀ i, Sec ((Scheme.Modules.pullback (j i).left).obj (F i)) ≃ₗ[K] K)
    (s : ∀ i, Γ(F i, ⊤)) :
    foldFibreScalar X F hF j e
      (pullbackGlobalSections (foldRationalPoint X j).left (foldBox X F) (foldSection X F s)) =
        ∏ i, e i (pullbackGlobalSections (j i).left (F i) (s i)) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact foldEmptyScalar_one (K := K)
  | succ n ih =>
    let j' := foldRationalPoint X (fun i => j i.succ)
    let G := foldBox X (fun i => F i.succ)
    let _ := hF 0
    let _ := foldBox_isQuasicoherent X (fun i => F i.succ) (fun i => hF i.succ)
    let _ := Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback (j 0).left (F 0)
    let _ := Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback j'.left G
    let e' := foldFibreScalar X (fun i => F i.succ) (fun i => hF i.succ)
      (fun i => j i.succ) (fun i => e i.succ)
    rw [Fin.prod_univ_succ]
    refine (boxFibreCoordinate_pure X.hom (foldProduct X n).hom (j 0).left j'.left
      ((Over.w (j 0)).trans (Over.w j').symm) (F 0) G (e 0) e' (s 0)
      (foldSection X (fun i => F i.succ) (fun i => s i.succ))).trans ?_
    exact congrArg (fun a => e 0 (pullbackGlobalSections (j 0).left (F 0) (s 0)) * a)
      (ih (fun i => F i.succ) (fun i => hF i.succ)
        (fun i => j i.succ) (fun i => e i.succ) (fun i => s i.succ))

set_option backward.isDefEq.respectTransparency false in
/-- A finite sum of pure sections evaluates as the sum of the products of the factor scalars. -/
theorem foldFibreScalar_sum_pure (X : Over Ground) {n : ℕ} (F : Fin n → X.left.Modules)
    (hF : ∀ i, (F i).IsQuasicoherent) (j : Fin n → (GroundPoint ⟶ X))
    (e : ∀ i, Sec ((Scheme.Modules.pullback (j i).left).obj (F i)) ≃ₗ[K] K)
    {I : Type*} (t : Finset I) (s : I → ∀ i, Γ(F i, ⊤)) :
    foldFibreScalar X F hF j e (pullbackGlobalSections (foldRationalPoint X j).left (foldBox X F)
        (∑ a ∈ t, foldSection X F (s a))) =
      ∑ a ∈ t, ∏ i, e i (pullbackGlobalSections (j i).left (F i) (s a i)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl (fun a _ => foldFibreScalar_pure X F hF j e (s a))

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.foldFibreScalar_pure
#print axioms SemaevGeometry.StacksProduct.foldFibreScalar_sum_pure
