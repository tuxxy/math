module

public import SemaevStacksBoxMonoidal

/-! Multiplication by a section on local pure tensors. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite PresheafOfModules
open scoped TensorProduct

universe u

namespace SemaevGeometry.StacksProduct

attribute [local instance] strictModules

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem sectionMultiply_app_unit_tmul {Z : Scheme.{u}} (M : Z.Modules) {L : Z.Modules}
    (s : 𝟙_ Z.Modules ⟶ L) (U : Z.Opens) (v : Γ(M,U)) :
    (sectionMultiply M s).val.app (op U) v =
      (tensorSheafUnit M L).app (op U) (v ⊗ₜ s.val.app (op U) (1 : Z.ringCatSheaf.obj.obj (op U))) := by
  let one : Z.ringCatSheaf.obj.obj (op U) := 1
  let q := (tensorSheafUnit M (𝟙_ Z.Modules)).app (op U) (v ⊗ₜ one)
  have ev : (ρ_ M).hom.val.app (op U) q = v := by
    have ev₀ := Stacks.TensorSheafWorld.rightUnitor_hom_val_app_tensorSheafUnit
      Z.sheaf Z.ringCatSheaf.property M (op U) v one
    exact ev₀.trans (one_smul _ _)
  have a : (ρ_ M).inv.val.app (op U) v = q :=
    (congrArg (fun z => (ρ_ M).inv.val.app (op U) z) ev.symm).trans
      (Stacks.SheafOfModules.inv_val_app_hom_val_app (ρ_ M) (op U) q)
  change (M ◁ s).val.app (op U) ((ρ_ M).inv.val.app (op U) v) = _
  exact (congrArg (fun x => (M ◁ s).val.app (op U) x) a).trans
    (Stacks.TensorSheafWorld.whiskerLeft_val_app_tensorSheafUnit Z.sheaf
      Z.ringCatSheaf.property (op U) M s v one)


set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplication is additive in its section. -/
theorem sectionMultiply_add {Z : Scheme.{u}} (M : Z.Modules) {L : Z.Modules}
    (s t : 𝟙_ Z.Modules ⟶ L) :
    sectionMultiply M (s + t) = sectionMultiply M s + sectionMultiply M t := by
  apply _root_.SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun U => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  let one : Z.ringCatSheaf.obj.obj U := 1
  change (sectionMultiply M (s+t)).val.app U v =
    (sectionMultiply M s).val.app U v + (sectionMultiply M t).val.app U v
  rw [sectionMultiply_app_unit_tmul, sectionMultiply_app_unit_tmul, sectionMultiply_app_unit_tmul]
  change (tensorSheafUnit M L).app U (v ⊗ₜ (s.val.app U one + t.val.app U one)) = _
  rw [TensorProduct.tmul_add, map_add]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by the zero section is the zero map. -/
theorem sectionMultiply_zero {Z : Scheme.{u}} (M L : Z.Modules) :
    sectionMultiply M (0 : 𝟙_ Z.Modules ⟶ L) = 0 := by
  have h := sectionMultiply_add M (0 : 𝟙_ Z.Modules ⟶ L) 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by a finite sum of sections is the sum of their multiplication maps. -/
theorem sectionMultiply_finset_sum {Z : Scheme.{u}} (M : Z.Modules) {L : Z.Modules} {ι : Type*}
    (I : Finset ι) (s : ι → (𝟙_ Z.Modules ⟶ L)) :
    sectionMultiply M (∑ j ∈ I, s j) = ∑ j ∈ I, sectionMultiply M (s j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [sectionMultiply_zero]
  | @insert a I ha ih => simp [Finset.sum_insert ha, sectionMultiply_add, ih]

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.sectionMultiply_app_unit_tmul

#print axioms SemaevGeometry.StacksProduct.sectionMultiply_finset_sum
