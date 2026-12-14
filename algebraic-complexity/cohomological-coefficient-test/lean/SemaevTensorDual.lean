module

public import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-! The dual tensor maps for products of polynomial charts. -/

@[expose] public section

namespace SemaevLastFall

open Module PiTensorProduct
open scoped TensorProduct

section

variable {R I : Type*} [CommRing R] [Fintype I]
variable {M N : I → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]

/-- The tensor of the factor dual maps is the dual of their tensor under
Mathlib's pairing of the tensor products. -/
theorem tensorDualDistrib_map (f : ∀ i, N i →ₗ[R] M i) :
    (dualDistrib (R := R) (M := N)).comp (PiTensorProduct.map fun i => (f i).dualMap) =
      (PiTensorProduct.map f).dualMap.comp (dualDistrib (R := R) (M := M)) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro ell
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp

/-- The compatibility is linear in a finite expansion into separable maps. -/
theorem tensorDualDistrib_map_sum {J : Type*} (s : Finset J) (c : J → R)
    (f : J → ∀ i, N i →ₗ[R] M i) :
    (dualDistrib (R := R) (M := N)).comp
      (∑ j ∈ s, c j • (PiTensorProduct.map fun i => (f j i).dualMap)) =
    (∑ j ∈ s, c j • PiTensorProduct.map (f j)).dualMap.comp
      (dualDistrib (R := R) (M := M)) := by
  apply LinearMap.ext
  intro ell
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, LinearMap.dualMap_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun y : R => c j • y) <|
    congrArg (fun e : Dual R (⨂[R] i, N i) => e x)
      (LinearMap.congr_fun (tensorDualDistrib_map (f j)) ell)

/-- When exterior factors retain ordinary multiplication, the tensor
pairing still intertwines finite sums of separable maps. -/
theorem mixedTensorDualDistrib_map_sum {A B J : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (s : Finset J) (c : J → R)
    (f : J → ∀ i, N i →ₗ[R] M i) (g : J → A →ₗ[R] B) :
    (TensorProduct.map (dualDistrib (R := R) (M := N)) (LinearMap.id : B →ₗ[R] B)).comp
      (∑ j ∈ s, c j • TensorProduct.map (PiTensorProduct.map fun i => (f j i).dualMap) (g j)) =
    (∑ j ∈ s, c j • TensorProduct.map (PiTensorProduct.map (f j)).dualMap (g j)).comp
      (TensorProduct.map (dualDistrib (R := R) (M := M)) (LinearMap.id : A →ₗ[R] A)) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun y => c j • y)
  rw [TensorProduct.map_map, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id,
    tensorDualDistrib_map]

end

end SemaevLastFall
