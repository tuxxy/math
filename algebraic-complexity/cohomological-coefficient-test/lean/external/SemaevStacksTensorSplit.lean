module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Tensor indexing and factor maps for the projective-line coefficient test. -/

public noncomputable section

open PiTensorProduct
open scoped TensorProduct

universe u v w x

namespace SemaevGeometry.StacksProduct

section Head

variable (k : Type u) [Field k]

private def sumHead (n : ℕ) : PUnit.{1} ⊕ Fin n ≃ Fin (n+1) where
  toFun
    | .inl _ => 0
    | .inr j => j.succ
  invFun := Fin.cases (.inl PUnit.unit) Sum.inr
  left_inv
    | .inl .unit => rfl
    | .inr j => by simp [Fin.cases_succ]
  right_inv := Fin.cases rfl (fun j => by simp [Fin.cases_succ])

/-- Isolate the first factor of a finite dependent tensor product. -/
noncomputable def splitFinTensor {n : ℕ} (M : Fin (n+1) → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] :
    (⨂[k] i, M i) ≃ₗ[k] M 0 ⊗[k] (⨂[k] i : Fin n, M i.succ) :=
  (PiTensorProduct.reindex k M (sumHead n).symm).trans <|
    (PiTensorProduct.tmulEquivDep k (fun i => M (sumHead n i))).symm.trans <|
      TensorProduct.congr (PiTensorProduct.subsingletonEquiv PUnit.unit) (LinearEquiv.refl k _)

/-- Pure tensors are split at the first coordinate. -/
theorem splitFinTensor_tprod {n : ℕ} (M : Fin (n+1) → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (a : ∀ i, M i) :
    splitFinTensor k M (tprod k a) = a 0 ⊗ₜ[k] tprod k (fun i : Fin n => a i.succ) := by
  simp only [splitFinTensor, LinearEquiv.trans_apply, reindex_tprod, tmulEquivDep_symm_apply]
  let L : (⨂[k] _ : PUnit.{1}, M 0) ≃ₗ[k] M 0 := PiTensorProduct.subsingletonEquiv PUnit.unit
  let E := LinearEquiv.refl k (⨂[k] i : Fin n, M i.succ)
  change TensorProduct.congr L E
    (tprod k (fun _ : PUnit.{1} => a 0) ⊗ₜ[k] tprod k (fun j : Fin n => a j.succ)) = _
  rw [TensorProduct.congr_tmul]
  simp only [L, E, subsingletonEquiv_apply_tprod, LinearEquiv.refl_apply]

/-- Splitting a dependent tensor commutes with the maps of its factors. -/
theorem splitFinTensor_map {n : ℕ} (M N : Fin (n+1) → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] (α : ∀ i, M i →ₗ[k] N i) :
    (splitFinTensor k N).toLinearMap ∘ₗ PiTensorProduct.map α =
      TensorProduct.map (α 0) (PiTensorProduct.map (fun i : Fin n => α i.succ)) ∘ₗ
        (splitFinTensor k M).toLinearMap := by
  apply PiTensorProduct.ext
  ext a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, splitFinTensor_tprod, TensorProduct.map_tmul]

end Head

variable {K : Type u} {I : Type v} {A : Type w} {B : Type x} [Field K]

variable {M N : I → Type u}
variable [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
variable [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]

/-- Separate the tensor factors into two prescribed sets of coordinate charts. -/
def separateTensor (e : A ⊕ B ≃ I)
    (L : A → Type u) (R : B → Type u)
    [∀ i, AddCommGroup (L i)] [∀ i, Module K (L i)]
    [∀ i, AddCommGroup (R i)] [∀ i, Module K (R i)]
    (l : ∀ i, M (e (.inl i)) ≃ₗ[K] L i) (r : ∀ i, M (e (.inr i)) ≃ₗ[K] R i) :
    (⨂[K] i, M i) ≃ₗ[K] (⨂[K] i, L i) ⊗[K] (⨂[K] i, R i) :=
  (PiTensorProduct.reindex K M e.symm).trans <|
    (PiTensorProduct.tmulEquivDep K (fun i => M (e i))).symm.trans
      (TensorProduct.congr (PiTensorProduct.congr l) (PiTensorProduct.congr r))

/-- A separated pure tensor retains the prescribed coordinates in each block. -/
theorem separateTensor_tprod (e : A ⊕ B ≃ I)
    (L : A → Type u) (R : B → Type u)
    [∀ i, AddCommGroup (L i)] [∀ i, Module K (L i)]
    [∀ i, AddCommGroup (R i)] [∀ i, Module K (R i)]
    (l : ∀ i, M (e (.inl i)) ≃ₗ[K] L i) (r : ∀ i, M (e (.inr i)) ≃ₗ[K] R i)
    (x : ∀ i, M i) :
    separateTensor e L R l r (tprod K x) =
      tprod K (fun i => l i (x (e (.inl i)))) ⊗ₜ[K] tprod K (fun i => r i (x (e (.inr i)))) := by
  simp only [separateTensor, LinearEquiv.trans_apply, reindex_tprod, tmulEquivDep_symm_apply,
    TensorProduct.congr_tmul, PiTensorProduct.congr_tprod]
  rfl

/-- Factor maps intertwine the separation whenever they commute with the chart maps. -/
theorem separateTensor_map (e : A ⊕ B ≃ I)
    (L : A → Type u) (R : B → Type u)
    (L' : A → Type u) (R' : B → Type u)
    [∀ i, AddCommGroup (L i)] [∀ i, Module K (L i)]
    [∀ i, AddCommGroup (R i)] [∀ i, Module K (R i)]
    [∀ i, AddCommGroup (L' i)] [∀ i, Module K (L' i)]
    [∀ i, AddCommGroup (R' i)] [∀ i, Module K (R' i)]
    (l : ∀ i, M (e (.inl i)) ≃ₗ[K] L i) (r : ∀ i, M (e (.inr i)) ≃ₗ[K] R i)
    (l' : ∀ i, N (e (.inl i)) ≃ₗ[K] L' i) (r' : ∀ i, N (e (.inr i)) ≃ₗ[K] R' i)
    (f : ∀ i, M i →ₗ[K] N i) (fL : ∀ i, L i →ₗ[K] L' i) (fR : ∀ i, R i →ₗ[K] R' i)
    (hL : ∀ i x, l' i (f (e (.inl i)) x) = fL i (l i x))
    (hR : ∀ i x, r' i (f (e (.inr i)) x) = fR i (r i x)) :
    (separateTensor e L' R' l' r').toLinearMap.comp (PiTensorProduct.map f) =
      (TensorProduct.map (PiTensorProduct.map fL) (PiTensorProduct.map fR)).comp
        (separateTensor e L R l r).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    LinearEquiv.coe_coe, separateTensor_tprod, TensorProduct.map_tmul, hL, hR]

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.splitFinTensor_map
#print axioms SemaevGeometry.StacksProduct.separateTensor_map
