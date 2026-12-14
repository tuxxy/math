module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Trace.Defs

/-!
# Trace with coefficients on affine schemes

The comparison between scheme pullback and extension of scalars respects
the actual adjunction units. Consequently a split scalar extension, such as
the trace splitting of a finite free algebra, splits scheme pullback on
quasi-coherent coefficient sheaves on an affine chart.
-/

public section

namespace SemaevGeometry.SchemeTrace

open AlgebraicGeometry CategoryTheory CategoryTheory.Category
open Opposite

universe u

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- On an affine map, global sections of the pushforward are restriction of
scalars of global sections. -/
noncomputable def pushforwardGlobalSectionsIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom := by
  exact Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op ⊤))

private noncomputable def affinePullbackAdjunction :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ⊣
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom :=
  ((tilde.adjunction (R := R)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)))
    |>.ofNatIsoRight (pushforwardGlobalSectionsIso φ)

private noncomputable def extensionSheafAdjunction :
    ModuleCat.extendScalars φ.hom ⋙ tilde.functor S ⊣
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom :=
  (ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S))

/-- Pullback of the sheaf of a module on an affine scheme is the sheaf of
the scalar extension of that module. This is the canonical mate under the
adjunction relating pullback and pushforward. -/
noncomputable def pullbackTildeIso :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  (affinePullbackAdjunction φ).leftAdjointUniq (extensionSheafAdjunction φ)

private noncomputable def pullbackGlobalSectionsIso (M : ModuleCat R) :
    (moduleSpecΓFunctor (R := R)).obj
        ((Scheme.Modules.pushforward (Spec.map φ)).obj
          ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M))) ≅
      (ModuleCat.extendScalars φ.hom ⋙ ModuleCat.restrictScalars φ.hom).obj M :=
  (pushforwardGlobalSectionsIso φ).app _ ≪≫
    (moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom).mapIso
      ((pullbackTildeIso φ).app M) ≪≫
    (ModuleCat.restrictScalars φ.hom).mapIso
      ((tilde.toTildeΓNatIso (R := S)).app ((ModuleCat.extendScalars φ.hom).obj M)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem unit_pullbackGlobalSectionsIso (M : ModuleCat R) :
    (tilde.adjunction (R := R)).unit.app M ≫
        (moduleSpecΓFunctor (R := R)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M)) ≫
        (pullbackGlobalSectionsIso φ M).hom =
      (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (affinePullbackAdjunction φ) (extensionSheafAdjunction φ) M
  unfold affinePullbackAdjunction extensionSheafAdjunction at h
  simp only [Adjunction.ofNatIsoRight_unit, Adjunction.comp_unit_app, NatTrans.comp_app] at h
  let b := (pushforwardGlobalSectionsIso φ).app
    ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M))
  let e := (moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom).mapIso
    ((pullbackTildeIso φ).app M)
  let c := (ModuleCat.restrictScalars φ.hom).mapIso
    ((tilde.toTildeΓNatIso (R := S)).app ((ModuleCat.extendScalars φ.hom).obj M))
  let a := (tilde.adjunction (R := R)).unit.app M ≫ (moduleSpecΓFunctor (R := R)).map
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M))
  apply (cancel_mono c.hom).mp
  change (a ≫ (b.hom ≫ (e.hom ≫ c.inv))) ≫ c.hom = _
  change (a ≫ b.hom) ≫ e.hom = _ at h
  calc
    _ = (a ≫ b.hom) ≫ ((e.hom ≫ c.inv) ≫ c.hom) := by simp only [Category.assoc]
    _ = (a ≫ b.hom) ≫ (e.hom ≫ c.inv ≫ c.hom) :=
      congrArg (fun f => (a ≫ b.hom) ≫ f) (Category.assoc e.hom c.inv c.hom)
    _ = (a ≫ b.hom) ≫ e.hom :=
      congrArg (fun f => (a ≫ b.hom) ≫ f) (c.inv_hom_id ▸ Category.comp_id e.hom)
    _ = _ := h

set_option backward.isDefEq.respectTransparency false in
/-- A retraction of the extension-of-scalars unit gives a retraction of the
actual scheme pullback unit on an affine quasi-coherent coefficient sheaf. -/
theorem scheme_pullback_unit_split_of_extension (M : ModuleCat R)
    (trace : (ModuleCat.extendScalars φ.hom ⋙ ModuleCat.restrictScalars φ.hom).obj M ⟶ M)
    (htrace : (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫ trace = 𝟙 M) :
    ∃ ρ : (Scheme.Modules.pushforward (Spec.map φ)).obj
        ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M)) ⟶ tilde M,
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M) ≫ ρ =
        𝟙 (tilde M) := by
  let F := tilde.functor R
  let P := (Scheme.Modules.pullback (Spec.map φ)).obj (F.obj M)
  let N := (Scheme.Modules.pushforward (Spec.map φ)).obj P
  let G := moduleSpecΓFunctor (R := R)
  let A := tilde.adjunction (R := R)
  let η : F.obj M ⟶ N := (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app _
  have : IsIso P.fromTildeΓ := isIso_fromTildeΓ_iff.mpr ⟨_, ⟨((pullbackTildeIso φ).app M).symm⟩⟩
  have : IsIso (A.counit.app N) := isIso_fromTildeΓ_pushforward φ P
  let t : G.obj N ⟶ M := (pullbackGlobalSectionsIso φ M).hom ≫ trace
  let ρ : N ⟶ F.obj M := inv (A.counit.app N) ≫ F.map t
  refine ⟨ρ, ?_⟩
  change η ≫ ρ = 𝟙 _
  have hInv : G.map (inv (A.counit.app N)) = A.unit.app (G.obj N) := by
    apply (cancel_mono (G.map (A.counit.app N))).mp
    rw [← G.map_comp, IsIso.inv_hom_id, G.map_id]
    exact (A.right_triangle_components N).symm
  apply (A.homEquiv M (F.obj M)).injective
  change A.unit.app M ≫ G.map (η ≫ ρ) = A.unit.app M ≫ G.map (𝟙 (F.obj M))
  suffices left : A.unit.app M ≫ G.map (η ≫ ρ) = A.unit.app M by
    exact left.trans ((congrArg (fun g => A.unit.app M ≫ g) (G.map_id (F.obj M))).trans
      (Category.comp_id _)).symm
  have hNat := (A.unit.naturality t).symm
  change A.unit.app (G.obj N) ≫ G.map (F.map t) = t ≫ A.unit.app M at hNat
  dsimp only [ρ]
  simp only [Functor.map_comp, hInv, hNat]
  have h := congrArg (fun f => f ≫ trace ≫ A.unit.app M) (unit_pullbackGlobalSectionsIso φ M)
  have hid : (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫ trace ≫ A.unit.app M =
      A.unit.app M := by
    rw [← Category.assoc, htrace]
    exact Category.id_comp _
  apply Eq.trans _ hid
  simpa only [t, Category.assoc] using h

open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false in
/-- The normalized trace of a finite free algebra splits pullback on the
actual quasi-coherent coefficient sheaf when its rank is invertible. -/
theorem scheme_pullback_unit_split_of_finiteFree_rankUnit (M : ModuleCat R) {I : Type u} [Fintype I]
    (basis : letI : Algebra R S := φ.hom.toAlgebra; Module.Basis I R S)
    (rankUnit : Rˣ) (rankEq : (rankUnit : R) = (Fintype.card I : R)) :
    ∃ ρ : (Scheme.Modules.pushforward (Spec.map φ)).obj
        ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M)) ⟶ tilde M,
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M) ≫ ρ =
        𝟙 (tilde M) := by
  let : Algebra R S := φ.hom.toAlgebra
  let tr : S ⊗[R] M →ₗ[R] M :=
    (↑(rankUnit⁻¹) : R) • ((TensorProduct.lid R M).toLinearMap.comp ((Algebra.trace R S).rTensor M))
  let E : ModuleCat R := (ModuleCat.restrictScalars φ.hom).obj ((ModuleCat.extendScalars φ.hom).obj M)
  let τ : E ⟶ M := ModuleCat.ofHom (X := E) (Y := M) tr
  apply scheme_pullback_unit_split_of_extension φ M τ
  apply ModuleCat.hom_ext
  ext x
  change (↑(rankUnit⁻¹) : R) • (Algebra.trace R S 1 • x) = x
  have traceOne : Algebra.trace R S 1 = (rankUnit : R) := by
    rw [← map_one (algebraMap R S), Algebra.trace_algebraMap_of_basis basis, nsmul_eq_mul,
      mul_one, rankEq]
  rw [traceOne, ← mul_smul]
  simp

/-- If the rank has scalar image one, the ordinary trace already gives the
splitting. This applies to the multiplication maps in the finite-field
progression used for the signed fibre twists. -/
theorem scheme_pullback_unit_split_of_finiteFree (M : ModuleCat R) {I : Type u} [Fintype I]
    (basis : letI : Algebra R S := φ.hom.toAlgebra; Module.Basis I R S)
    (degreeOne : (Fintype.card I : R) = 1) :
    ∃ ρ : (Scheme.Modules.pushforward (Spec.map φ)).obj
        ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M)) ⟶ tilde M,
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M) ≫ ρ =
        𝟙 (tilde M) :=
  scheme_pullback_unit_split_of_finiteFree_rankUnit φ M basis 1 degreeOne.symm

end SemaevGeometry.SchemeTrace
