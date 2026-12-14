module

public import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.Normalized
public import StacksFrontier.AlgebraicGeometry.ProjectionFormulaInvertible.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorRightUnit
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSectionsTuples
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
public import StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
public import SemaevGlobalTrace

/-!
# Cohomology transfer along an affine morphism

Combine the affine cohomology comparison with a retraction of a coefficient
sheaf from a pushforward. For the Semaev geometric argument, the retraction
comes from normalized trace for a finite locally free morphism.
-/

public section

namespace SemaevGeometry.StacksCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.RingedSpace

universe u

/-- A coefficient sheaf that retracts from the pushforward of a
quasi-coherent sheaf along an affine morphism has vanishing cohomology in
every degree in which the upstairs sheaf does. -/
theorem isZero_Hgroup_of_affine_pushforward_retract {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsAffineHom f] (N : X.Modules) [N.IsQuasicoherent] (M : Y.Modules)
    (i : ℕ) (pull : M ⟶ (Scheme.Modules.pushforward f).obj N)
    (trace : (Scheme.Modules.pushforward f).obj N ⟶ M) (split : pull ≫ trace = 𝟙 M)
    (upstairs : IsZero (Hgroup X.ringCatSheaf ⊤ i N)) :
    IsZero (Hgroup Y.ringCatSheaf ⊤ i M) := by
  let F := Hfunctor Y.ringCatSheaf ⊤ i
  let e := (Stacks.AffineCohomologyResolution.cohomologyPushforwardIso f i).app
    ⟨N, inferInstance⟩
  have vanish : IsZero (F.obj ((Scheme.Modules.pushforward f).obj N)) :=
    upstairs.of_iso e.symm
  apply (IsZero.iff_id_eq_zero _).mpr
  change 𝟙 (F.obj M) = 0
  calc
    _ = F.map (𝟙 M) := (F.map_id M).symm
    _ = F.map (pull ≫ trace) := congrArg F.map split.symm
    _ = F.map pull ≫ F.map trace := F.map_comp pull trace
    _ = _ := (congrArg (fun a => a ≫ F.map trace) (vanish.eq_of_tgt (F.map pull) 0)).trans zero_comp

private theorem transport_retraction {C D : Type*} [Category C] [Category D]
    (T : C ⥤ D) {A B : C} {A' B' : D} (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 A)
    (eA : A' ≅ T.obj A) (eB : T.obj B ≅ B') :
    ∃ j : A' ⟶ B', ∃ s : B' ⟶ A', j ≫ s = 𝟙 A' := by
  refine ⟨eA.hom ≫ T.map i ≫ eB.hom, eB.inv ≫ T.map r ≫ eA.inv, ?_⟩
  simp [← T.map_comp_assoc, h]

set_option backward.isDefEq.respectTransparency false in
/-- A retraction of the structure sheaf from the pushforward of the
structure sheaf induces a retraction for every invertible coefficient
sheaf. This is the ordinary projection formula applied to the split maps. -/
theorem invertible_retracts_from_pushforward_of_structure {X Y : Scheme.{u}}
    (f : X ⟶ Y) (L : Y.Modules)
    [Stacks.SheafOfModules.IsInvertible Y.toRingedSpace.sheaf.obj
      (structureRingSheaf Y.toRingedSpace).property L]
    (i : SheafOfModules.unit Y.ringCatSheaf ⟶
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))
    (r : (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      SheafOfModules.unit Y.ringCatSheaf) (h : i ≫ r = 𝟙 _) :
    ∃ j : L ⟶ (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L),
      ∃ s : (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L) ⟶ L,
        j ≫ s = 𝟙 L := by
  let T := (Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨Y.presheaf, Y.IsSheaf⟩).flip.obj L
  let eA : L ≅ T.obj (SheafOfModules.unit Y.ringCatSheaf) :=
    (Stacks.unitSheafTensorIso (O := ⟨Y.presheaf, Y.IsSheaf⟩) L).symm
  let eB : T.obj ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)) ≅
      (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L) :=
    (Stacks.ProjectionFormula.projectionFormulaIso f.toLRSHom.toShHom
      (SheafOfModules.unit X.ringCatSheaf) L) ≪≫
      (Scheme.Modules.pushforward f).mapIso (Stacks.unitSheafTensorIso
        (O := ⟨X.presheaf, X.IsSheaf⟩) ((Scheme.Modules.pullback f).obj L))
  exact transport_retraction T i r h eA eB

set_option backward.isDefEq.respectTransparency false in
/-- The normalized structure trace and the projection formula give the
downstairs vanishing for an invertible sheaf once its pullback vanishes. -/
theorem isZero_Hgroup_of_affine_structure_retract {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsAffineHom f] (L : Y.Modules)
    [Stacks.SheafOfModules.IsInvertible Y.toRingedSpace.sheaf.obj
      (structureRingSheaf Y.toRingedSpace).property L]
    [((Scheme.Modules.pullback f).obj L).IsQuasicoherent]
    (i : SheafOfModules.unit Y.ringCatSheaf ⟶
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))
    (r : (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      SheafOfModules.unit Y.ringCatSheaf) (h : i ≫ r = 𝟙 _) (q : ℕ)
    (upstairs : IsZero (Hgroup X.ringCatSheaf ⊤ q ((Scheme.Modules.pullback f).obj L))) :
    IsZero (Hgroup Y.ringCatSheaf ⊤ q L) := by
  obtain ⟨j, s, split⟩ := invertible_retracts_from_pushforward_of_structure f L i r h
  exact isZero_Hgroup_of_affine_pushforward_retract f _ L q j s split upstairs

set_option backward.isDefEq.respectTransparency false in
/-- A finite locally free morphism of invertible rank has a global
normalized trace. The affine bases used for its construction are obtained
from the local presentation in the rank typeclass. -/
theorem structure_unit_split_of_finiteLocallyFree {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : ℕ) [rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f e]
    (rankUnit : Γ(Y, (⊤ : Y.Opens))ˣ) (rankEq : (rankUnit : Γ(Y, (⊤ : Y.Opens))) = e) :
    ∃ ρ : (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
        SheafOfModules.unit Y.ringCatSheaf,
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫ ρ = 𝟙 _ := by
  classical
  let M := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)
  have hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M e :=
    rank.toIsFiniteLocallyFreeOfRank
  obtain ⟨q, hq, hr⟩ := hM.exists_isFiniteLocallyFreeOfRankData
  let I := {p : Y.affineOpens × q.I // (p.1 : Y.Opens) ≤ q.X p.2}
  let U (p : I) : Y.Opens := p.1.1
  have hU : Opens.IsBasis (Set.range U) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨V, g, ⟨i, ⟨g'⟩⟩, hxV⟩ := q.coversTop W x hx
    obtain ⟨W', hW', hxW', hWV⟩ := (Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens) hxV
    exact ⟨W', ⟨⟨(⟨W', hW'⟩, i), hWV.trans g'.le⟩, rfl⟩, hxW', hWV.trans g.le⟩
  let r (p : I) := Units.map ((Y.presheaf.map (homOfLE (le_top : U p ≤ ⊤)).op).hom.toMonoidHom)
    rankUnit
  refine SemaevGeometry.GlobalTrace.structure_unit_split_of_affine_basis f U hU
    (fun p => p.1.1.2) e (fun p => ?_) r (fun p => ?_)
  · let i := p.1.2
    let σ := (hr i).some
    let W := U p
    let V : Over (q.X i) := Over.mk (homOfLE p.2)
    have : Fintype (q.generators i).I := Fintype.ofEquiv _ σ.symm
    let E₁ := Stacks.SheafOfModules.freeSectionsIso (R := Y.ringCatSheaf.over (q.X i))
      (q.generators i).I (op V)
    let E₂ := (SheafOfModules.evaluation _ (op V)).mapIso (asIso (q.generators i).π)
    let L : (Fin e → Y.ringCatSheaf.obj.obj (op W)) ≃ₗ[Y.ringCatSheaf.obj.obj (op W)]
        M.val.obj (op W) :=
      (LinearEquiv.funCongrLeft _ _ σ.symm).symm ≪≫ₗ (E₁ ≪≫ E₂).toLinearEquiv
    let : Algebra Γ(Y, W) Γ(X, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
    exact (Pi.basisFun Γ(Y, W) (Fin e)).map L
  · let res := (Y.presheaf.map (homOfLE (le_top : U p ≤ ⊤)).op).hom
    change res (rankUnit : Γ(Y, (⊤ : Y.Opens))) = e
    rw [rankEq, map_natCast]

set_option backward.isDefEq.respectTransparency false in
/-- A finite locally free pullback of invertible rank detects vanishing of
cohomology of a line bundle. This combines global normalized trace,
projection formula and affine cohomology comparison. -/
theorem isZero_Hgroup_of_finiteLocallyFree_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f e]
    (rankUnit : Γ(Y, (⊤ : Y.Opens))ˣ) (rankEq : (rankUnit : Γ(Y, (⊤ : Y.Opens))) = e)
    (L : Y.Modules)
    [Stacks.SheafOfModules.IsInvertible Y.toRingedSpace.sheaf.obj
      (structureRingSheaf Y.toRingedSpace).property L]
    [((Scheme.Modules.pullback f).obj L).IsQuasicoherent] (q : ℕ)
    (upstairs : IsZero (Hgroup X.ringCatSheaf ⊤ q ((Scheme.Modules.pullback f).obj L))) :
    IsZero (Hgroup Y.ringCatSheaf ⊤ q L) := by
  obtain ⟨ρ, hρ⟩ := structure_unit_split_of_finiteLocallyFree f e rankUnit rankEq
  exact isZero_Hgroup_of_affine_structure_retract f L _ ρ hρ q upstairs

/-- A rank invertible in the field stays invertible in the global functions
on a scheme over that field. -/
theorem isUnit_global_rank_of_ne_zero_in_field {X : Scheme.{u}} {K : Type u} [Field K]
    (g : X ⟶ Spec (CommRingCat.of K)) (e : ℕ) (he : (e : K) ≠ 0) :
    IsUnit (e : Γ(X, (⊤ : X.Opens))) := by
  let α : K →+* Γ(X, (⊤ : X.Opens)) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr he).map α

set_option backward.isDefEq.respectTransparency false in
/-- An anti-ample line bundle has vanishing in a given degree if the high
tensor powers have that vanishing and an unbounded progression of square
powers is realized as finite locally free pullbacks of invertible degree.
The geometric inputs for the signed fibre are the high-power vanishing
from Serre duality and the square-power identity for multiplication maps. -/
theorem isZero_Hgroup_of_large_square_pullbacks {X : Scheme.{u}}
    (L : X.Modules) [hInv : Stacks.Ample.IsInvertibleModule X L] (q threshold step : ℕ)
    (hstep : 0 < step) (maps : ℕ → (X ⟶ X)) (rank : ℕ → ℕ)
    (finiteLocallyFree : ∀ j, Stacks.Morphisms.IsFiniteLocallyFreeOfRank (maps j) (rank j))
    (rankInvertible : ∀ j, IsUnit (rank j : Γ(X, (⊤ : X.Opens))))
    (power : ∀ j, Nonempty ((Scheme.Modules.pullback (maps j)).obj L ≅
      Stacks.Ample.tensorPowModule X L (((1 + step*j)^2 : ℕ) : ℤ)))
    (highVanishing : ∀ n : ℕ, threshold ≤ n →
      IsZero (Hgroup X.ringCatSheaf ⊤ q (Stacks.Ample.tensorPowModule X L (n : ℤ)))) :
    IsZero (Hgroup X.ringCatSheaf ⊤ q L) := by
  let f := maps threshold
  let n := 1 + step*threshold
  have large : threshold ≤ n^2 := by
    calc
      threshold ≤ step*threshold := Nat.le_mul_of_pos_left _ hstep
      _ ≤ n := Nat.le_add_left _ _
      _ ≤ n^2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ (by dsimp [n]; omega)
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f (rank threshold) :=
    finiteLocallyFree threshold
  have : Stacks.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
      (structureRingSheaf X.toRingedSpace).property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hInv
  have : L.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have : ((Scheme.Modules.pullback f).obj L).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback f L
  obtain ⟨unit, unitEq⟩ := rankInvertible threshold
  obtain ⟨powerIso⟩ := power threshold
  exact isZero_Hgroup_of_finiteLocallyFree_pullback f (rank threshold) unit unitEq L q
    ((highVanishing (n^2) large).of_iso ((Hfunctor X.ringCatSheaf ⊤ q).mapIso powerIso))

end SemaevGeometry.StacksCohomology

#print axioms SemaevGeometry.StacksCohomology.isZero_Hgroup_of_affine_pushforward_retract
#print axioms SemaevGeometry.StacksCohomology.isZero_Hgroup_of_affine_structure_retract
#print axioms SemaevGeometry.StacksCohomology.isZero_Hgroup_of_finiteLocallyFree_pullback
#print axioms SemaevGeometry.StacksCohomology.isZero_Hgroup_of_large_square_pullbacks
