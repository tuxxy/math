module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Trace.Basic

/-!
# Trace across affine restrictions

The finite-free algebra trace is compatible with base change. The restriction
of an affine morphism to a smaller affine open gives the required pushout of
coordinate rings.
-/

public section

namespace SemaevGeometry.GlobalTrace

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped TensorProduct

/-- Trace of a finite free algebra commutes with an arbitrary base change
represented by a pushout. The changed base need not be a localization. -/
theorem trace_map_of_isPushout {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C] [Algebra.IsPushout R A B C]
    [Module.Free R B] [Module.Finite R B] (b : B) :
    Algebra.trace A C (algebraMap B C b) = algebraMap R A (Algebra.trace R B b) := by
  let e := Algebra.IsPushout.equiv R A B C
  have he : e ((1 : A) ⊗ₜ[R] b) = algebraMap B C b := by
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  rw [← he, Algebra.trace_eq_of_algEquiv, Algebra.trace_apply, ← Algebra.baseChange_lmul,
    LinearMap.trace_baseChange, Algebra.trace_apply]

universe u

/-- For an affine morphism, restriction of coordinate rings between affine
opens is an algebra base change. This is the geometric input for gluing
the traces on the affine opens. -/
theorem isPushout_app_restrict {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    IsPushout (f.app U) (X.presheaf.map (homOfLE h).op)
      (Y.presheaf.map (homOfLE (f.preimage_mono h)).op) (f.app V) := by
  have hpb : IsPullback (Y.homOfLE (f.preimage_mono h)) (f ∣_ V)
      (f ∣_ U) (X.homOfLE h) := by
    refine (IsOpenImmersion.isPullback (f ∣_ V) (Y.homOfLE (f.preimage_mono h))
      (X.homOfLE h) (f ∣_ U) (morphismRestrict_homOfLE f V U h).symm ?_).flip
    rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE,
      ← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage]
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : IsAffine (f ⁻¹ᵁ U).toScheme := hU.preimage f
  have hp := isPushout_appTop_of_isPullback hpb
  have appComp (A : X.Opens) :
      (f ∣_ A).appTop ≫ (f ⁻¹ᵁ A).topIso.hom = A.topIso.hom ≫ f.app A := by
    have w := (arrowResLEAppIso f A _ le_rfl).hom.w.symm
    change (f.resLE A (f ⁻¹ᵁ A) le_rfl).appTop ≫ (f ⁻¹ᵁ A).topIso.hom =
      A.topIso.hom ≫ f.appLE A (f ⁻¹ᵁ A) le_rfl at w
    rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at w
    exact w
  exact hp.of_iso U.topIso (f ⁻¹ᵁ U).topIso V.topIso (f ⁻¹ᵁ V).topIso
    (appComp U) (X.restrictFunctorΓ.hom.naturality (homOfLE h).op)
    (Y.restrictFunctorΓ.hom.naturality (homOfLE (f.preimage_mono h)).op) (appComp V)

section SectionTrace

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

private noncomputable def traceAtOpen (U : X.Opens) :
    ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)).val.obj (op U) ⟶
      (SheafOfModules.unit X.ringCatSheaf).val.obj (op U) := by
  let : Algebra Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  change ModuleCat.of Γ(X, U) Γ(Y, f ⁻¹ᵁ U) ⟶ ModuleCat.of Γ(X, U) Γ(X, U)
  exact ModuleCat.ofHom (Algebra.trace Γ(X, U) Γ(Y, f ⁻¹ᵁ U))

set_option backward.isDefEq.respectTransparency false in
private theorem traceAtOpen_restrict [IsAffineHom f] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) {e : ℕ}
    (basis : letI : Algebra Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra;
      Module.Basis (Fin e) Γ(X, U) Γ(Y, f ⁻¹ᵁ U))
    (b : Γ(Y, f ⁻¹ᵁ U)) :
    traceAtOpen f V ((Y.presheaf.map (homOfLE (f.preimage_mono h)).op) b) =
      (X.presheaf.map (homOfLE h).op) (traceAtOpen f U b) := by
  let : Algebra Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : Algebra Γ(X, V) Γ(Y, f ⁻¹ᵁ V) := (f.app V).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  let : Algebra Γ(Y, f ⁻¹ᵁ U) Γ(Y, f ⁻¹ᵁ V) :=
    (Y.presheaf.map (homOfLE (f.preimage_mono h)).op).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(Y, f ⁻¹ᵁ V) :=
    (f.app U ≫ Y.presheaf.map (homOfLE (f.preimage_mono h)).op).hom.toAlgebra
  have hsq := isPushout_app_restrict f hU hV h
  have : IsScalarTower Γ(X, U) Γ(X, V) Γ(Y, f ⁻¹ᵁ V) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change (f.app U ≫ Y.presheaf.map (homOfLE (f.preimage_mono h)).op).hom x =
        (X.presheaf.map (homOfLE h).op ≫ f.app V).hom x
      rw [hsq.w]
  have : IsScalarTower Γ(X, U) Γ(Y, f ⁻¹ᵁ U) Γ(Y, f ⁻¹ᵁ V) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsPushout Γ(X, U) Γ(X, V) Γ(Y, f ⁻¹ᵁ U) Γ(Y, f ⁻¹ᵁ V) :=
    CommRingCat.isPushout_iff_isPushout.mp hsq.flip
  have : Module.Free Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := Module.Free.of_basis basis
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := Module.Finite.of_basis basis
  exact trace_map_of_isPushout (R := Γ(X, U)) (A := Γ(X, V)) (B := Γ(Y, f ⁻¹ᵁ U))
    (C := Γ(Y, f ⁻¹ᵁ V)) b

end SectionTrace

section GlueTrace

variable {X : Scheme.{u}} (F G : X.Modules) {I : Type*} (U : I → X.Opens)
  (hU : Opens.IsBasis (Set.range U))
  (localMap : ∀ i, F.val.obj (op (U i)) ⟶ G.val.obj (op (U i)))
  (compatible : ∀ i j (h : U j ≤ U i) (s : F.val.obj (op (U i))),
    localMap j (F.val.map (homOfLE h).op s) = G.val.map (homOfLE h).op (localMap i s))

set_option backward.isDefEq.respectTransparency false in
private noncomputable def additiveExtension : F.presheaf ⟶ G.presheaf := by
  let tr : (inducedFunctor U).op ⋙ F.presheaf ⟶ (inducedFunctor U).op ⋙ G.presheaf :=
    { app := fun i => (forget₂ _ AddCommGrpCat).map (localMap i.unop)
      naturality := by
        intro i j a
        ext s
        exact compatible i.unop j.unop a.unop.hom.le s }
  exact TopCat.Sheaf.restrictHomEquivHom F.presheaf
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj G) hU tr

set_option backward.isDefEq.respectTransparency false in
private theorem additiveExtension_apply (i : I) (s : F.val.obj (op (U i))) :
    (additiveExtension F G U hU localMap compatible).app (op (U i)) s = localMap i s := by
  unfold additiveExtension
  rw [TopCat.Sheaf.extend_hom_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
private noncomputable def moduleHomOfBasis : F ⟶ G := by
  let a := additiveExtension F G U hU localMap compatible
  refine ⟨{ app := fun V => ModuleCat.homMk (a.app V) (fun r => ?_)
            naturality := ?_ }⟩
  · ext s
    change (r • (show G.val.obj V from a.app V s)) =
      (show G.val.obj V from a.app V (r • (show F.val.obj V from s)))
    apply G.isSheaf.section_ext
    intro x hx
    obtain ⟨W, hW, hxi, hi⟩ := Opens.isBasis_iff_nbhd.mp hU hx
    obtain ⟨i, rfl⟩ := hW
    refine ⟨_, hi, hxi, ?_⟩
    let j := (homOfLE hi).op
    have natural (t : F.val.obj V) :
        G.val.map j (a.app V t) = a.app (op (U i)) (F.val.map j t) :=
      congrArg (fun m : F.presheaf.obj V ⟶ G.presheaf.obj (op (U i)) => m t)
        (a.naturality j).symm
    change G.val.map j (r • (show G.val.obj V from a.app V s)) =
      G.val.map j (a.app V (r • (show F.val.obj V from s)))
    rw [G.val.map_smul, natural, natural, F.val.map_smul]
    dsimp only [a]
    rw [additiveExtension_apply F G U hU localMap compatible,
      additiveExtension_apply F G U hU localMap compatible]
    exact (ModuleCat.Hom.hom (localMap i)).map_smul _ _ |>.symm
  · intro V W j
    apply ModuleCat.hom_ext
    ext s
    exact congr($(a.naturality j) s)

set_option backward.isDefEq.respectTransparency false in
private theorem moduleHomOfBasis_app (i : I) (s : F.val.obj (op (U i))) :
    (moduleHomOfBasis F G U hU localMap compatible).val.app (op (U i)) s = localMap i s :=
  additiveExtension_apply F G U hU localMap compatible i s

end GlueTrace

set_option backward.isDefEq.respectTransparency false in
/-- A finite free affine basis with invertible constant rank gives a
global normalized trace that retracts the canonical structure-sheaf map.
Only the stated local bases are needed. The maps on their overlap commute
by base change of trace, so the resulting splitting is a morphism of sheaves. -/
theorem structure_unit_split_of_affine_basis {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f]
    {I : Type*} (U : I → X.Opens) (hU : Opens.IsBasis (Set.range U))
    (affine : ∀ i, IsAffineOpen (U i)) (e : ℕ)
    (basis : ∀ i, letI : Algebra Γ(X, U i) Γ(Y, f ⁻¹ᵁ U i) := (f.app (U i)).hom.toAlgebra;
      Module.Basis (Fin e) Γ(X, U i) Γ(Y, f ⁻¹ᵁ U i))
    (rankUnit : ∀ i, Γ(X, U i)ˣ) (rankEq : ∀ i, (rankUnit i : Γ(X, U i)) = e) :
    ∃ ρ : (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
        SheafOfModules.unit X.ringCatSheaf,
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫ ρ = 𝟙 _ := by
  let F := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)
  let G : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let a (i : I) : Γ(X, U i) := ↑((rankUnit i)⁻¹)
  let tr (i : I) : F.val.obj (op (U i)) ⟶ G.val.obj (op (U i)) := by
    let : Algebra Γ(X, U i) Γ(Y, f ⁻¹ᵁ U i) := (f.app (U i)).hom.toAlgebra
    change ModuleCat.of Γ(X, U i) Γ(Y, f ⁻¹ᵁ U i) ⟶ ModuleCat.of Γ(X, U i) Γ(X, U i)
    exact ModuleCat.ofHom (a i • Algebra.trace Γ(X, U i) Γ(Y, f ⁻¹ᵁ U i))
  have htr (i j : I) (h : U j ≤ U i) (b : F.val.obj (op (U i))) :
      tr j (F.val.map (homOfLE h).op b) = G.val.map (homOfLE h).op (tr i b) := by
    let res := (X.presheaf.map (homOfLE h).op).hom
    have resUnit : Units.map res.toMonoidHom (rankUnit i) = rankUnit j := by
      apply Units.ext
      change res (rankUnit i : Γ(X, U i)) = (rankUnit j : Γ(X, U j))
      rw [rankEq i, rankEq j, map_natCast]
    have resInverse : res (a i) = a j := by
      change (↑((Units.map res.toMonoidHom) ((rankUnit i)⁻¹)) : Γ(X, U j)) = a j
      rw [map_inv, resUnit]
    change a j * (show Γ(X, U j) from traceAtOpen f (U j)
      ((Y.presheaf.map (homOfLE (f.preimage_mono h)).op) b)) =
        res (a i * (show Γ(X, U i) from traceAtOpen f (U i) b))
    rw [traceAtOpen_restrict f (affine i) (affine j) h (basis i), map_mul, resInverse]
  let ρ := moduleHomOfBasis F G U hU tr htr
  refine ⟨ρ, ?_⟩
  apply (Scheme.Modules.toPresheaf X).map_injective
  apply TopCat.Sheaf.hom_ext G.presheaf ((SheafOfModules.toSheaf X.ringCatSheaf).obj G) hU
  intro i
  ext x
  change ρ.val.app (op (U i)) ((f.app (U i)) x) = x
  change (moduleHomOfBasis F G U hU tr htr).val.app (op (U i)) ((f.app (U i)) x) = x
  rw [moduleHomOfBasis_app F G U hU tr htr]
  let : Algebra Γ(X, U i) Γ(Y, f ⁻¹ᵁ U i) := (f.app (U i)).hom.toAlgebra
  change a i * Algebra.trace Γ(X, U i) Γ(Y, f ⁻¹ᵁ U i)
    (algebraMap Γ(X, U i) Γ(Y, f ⁻¹ᵁ U i) (show Γ(X, U i) from x)) =
      (show Γ(X, U i) from x)
  rw [Algebra.trace_algebraMap_of_basis (basis i), nsmul_eq_mul, Fintype.card_fin,
    ← rankEq i, ← mul_assoc]
  dsimp only [a]
  simp

end SemaevGeometry.GlobalTrace
