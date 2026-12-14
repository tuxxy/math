module

public import SemaevSchemeMatrix
public import StacksFrontier.AlgebraicGeometry.FiberRank.ConstantStalkRank
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AlgClosedField
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange
public import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
public import Mathlib.Algebra.Module.Torsion.Basic

/-! Read the rank of a finite étale scalar map from the torsion subgroup of
rational points. The kernel size determines the normalization of trace in
positive characteristic. -/

public noncomputable section

namespace SemaevGeometry.StacksKernelRank

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open Stacks.Morphisms
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K]

local notation "Base" => Spec (CommRingCat.of K)
local notation "FieldPoint" => 𝟙_ (Over Base)

set_option backward.isDefEq.respectTransparency false in
private def kernelEquivFibreSections (A : Over Base) [GrpObj A] (d : ℤ) :
    {a : FieldPoint ⟶ A // a ^ d = 1} ≃
      {s : Base ⟶ pullback ((𝟙 A : A ⟶ A) ^ d).left (1 : FieldPoint ⟶ A).left //
        s ≫ pullback.snd _ _ = 𝟙 _} := by
  let f : A ⟶ A := (𝟙 A : A ⟶ A) ^ d
  let o : FieldPoint ⟶ A := 1
  have pow_eq (a : FieldPoint ⟶ A) : a ≫ f = a ^ d := by
    rw [GrpObj.comp_zpow, Category.comp_id]
  have hr : pullback.fst f.left o.left ≫ A.hom = pullback.snd f.left o.left := by
    rw [← Over.w f, ← Category.assoc, pullback.condition, Category.assoc, Over.w o]
    exact Category.comp_id _
  change {a : FieldPoint ⟶ A // a ^ d = o} ≃
    {s : Base ⟶ pullback f.left o.left // s ≫ pullback.snd _ _ = 𝟙 _}
  refine
    { toFun := fun a => ⟨pullback.lift a.val.left (𝟙 _) (by
        rw [← Over.comp_left, pow_eq, a.property, Category.id_comp]), pullback.lift_snd ..⟩
      invFun := fun s => ⟨Over.homMk (s.val ≫ pullback.fst _ _) (by
        rw [Category.assoc, hr, s.property]
        rfl), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [← pow_eq]
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    change (s.val ≫ pullback.fst _ _) ≫ _ = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.property, Category.id_comp]
  · intro a
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact pullback.lift_fst ..
  · intro s
    apply Subtype.ext
    exact pullback.hom_ext (pullback.lift_fst ..) ((pullback.lift_snd ..).trans s.property.symm)

/-- Over a connected scheme, finite local freeness gives a single rank. -/
private theorem exists_rank_of_connected {X Y : Scheme.{u}} [ConnectedSpace Y]
    (f : X ⟶ Y) [hf : IsFiniteLocallyFree f] :
    ∃ r : ℕ, IsFiniteLocallyFreeOfRank f r := by
  let M := pushforwardStructureSheaf f
  let hm : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} M := hf.toIsFiniteLocallyFree
  let : Stacks.FiniteLocallyFree.IsFiniteLocallyFree.{u,u,u} M :=
    (Stacks.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry M).mpr hm
  obtain ⟨r, hr⟩ := (Scheme.Modules.isLocallyConstant_fiberRank M).exists_eq_const
  refine ⟨r, .mk (toIsAffineHom := hf.toIsAffineHom) (toIsFiniteLocallyFreeOfRank := ?_)⟩
  exact Scheme.Modules.isFiniteLocallyFreeOfRank_of_forall_fiberRank_eq M r (congrFun hr)

/-- The rank of a finite locally free étale scalar map on a connected group scheme
is the size of its geometric kernel. -/
theorem zpow_rank_eq_card_torsion [IsAlgClosed K] (A : Over Base)
    [GrpObj A] [IsCommMonObj A] [ConnectedSpace A.left] (d : ℤ)
    [IsFiniteLocallyFree ((𝟙 A : A ⟶ A) ^ d).left]
    [Etale ((𝟙 A : A ⟶ A) ^ d).left] :
    let T := AddSubgroup.torsionBy (Additive (FieldPoint ⟶ A)) d
    Finite T ∧ IsFiniteLocallyFreeOfRank ((𝟙 A : A ⟶ A) ^ d).left (Nat.card T) := by
  let f := ((𝟙 A : A ⟶ A) ^ d).left
  let o := (1 : FieldPoint ⟶ A).left
  let π := pullback.snd f o
  obtain ⟨r, hr⟩ := exists_rank_of_connected f
  let : IsFiniteLocallyFreeOfRank f r := hr
  let hπ : IsFiniteLocallyFreeOfRank π r :=
    IsFiniteLocallyFreeOfRank.of_isPullback (IsPullback.of_hasPullback f o)
  let T := AddSubgroup.torsionBy (Additive (FieldPoint ⟶ A)) d
  let e₁ : T ≃ {a : FieldPoint ⟶ A // a ^ d = 1} :=
    Equiv.subtypeEquiv Additive.toMul (fun a => by
      change d • a = 0 ↔ a.toMul ^ d = 1
      rw [← toMul_zsmul, ← toMul_zero, Additive.toMul.injective.eq_iff])
  let e := e₁.trans (kernelEquivFibreSections A d)
  obtain ⟨hfin, -⟩ := finite_and_card_sections_le_of_isFiniteLocallyFreeOfRank π r hπ
  let : Finite {s : Base ⟶ pullback f o // s ≫ π = 𝟙 _} := hfin
  have hc : Nat.card T = r :=
    (Nat.card_congr e).trans (card_sections_of_etale_of_isAlgClosed π r hπ inferInstance)
  exact ⟨Finite.of_equiv _ e.symm, hc.symm ▸ hr⟩

end SemaevGeometry.StacksKernelRank

#print axioms SemaevGeometry.StacksKernelRank.zpow_rank_eq_card_torsion
