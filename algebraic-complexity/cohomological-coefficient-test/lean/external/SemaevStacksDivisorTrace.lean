module

public import SemaevStacksCohomology
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Comp
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback

/-! Trace detects vanishing on the zero scheme of the coefficient section. -/

public section

namespace SemaevGeometry.StacksCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Morphisms
open Stacks.RingedSpace TopologicalSpace

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a finite locally free cover of invertible rank to a closed
subscheme and transfer vanishing from its scheme-theoretic inverse image. -/
theorem isZero_Hgroup_of_finiteLocallyFree_idealComap {K : Type u} [Field K]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (base : Y ⟶ Spec (.of K))
    (rank : ℕ) (rankF : IsFiniteLocallyFreeOfRank f rank) (nonzero : (rank : K) ≠ 0)
    (I : Y.IdealSheafData) (V : Y.Modules)
    (invV : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property V) (q : ℕ)
    (upstairs : let D := I.comap f
      IsZero (Hgroup D.subscheme.ringCatSheaf ⊤ q
        ((Scheme.Modules.pullback D.subschemeι).obj ((Scheme.Modules.pullback f).obj V)))) :
    IsZero (Hgroup I.subscheme.ringCatSheaf ⊤ q ((Scheme.Modules.pullback I.subschemeι).obj V)) := by
  let D := I.comap f
  let η := I.comapIso f
  let s := pullback.snd f I.subschemeι
  let g := η.hom ≫ s
  let L := (Scheme.Modules.pullback I.subschemeι).obj V
  let _ := rankF
  have rankS : IsFiniteLocallyFreeOfRank s rank :=
    IsFiniteLocallyFreeOfRank.of_isPullback (IsPullback.of_hasPullback f I.subschemeι)
  let _ : IsFiniteLocallyFreeOfRank g rank := isFiniteLocallyFreeOfRank_precomp η s rankS
  have square : g ≫ I.subschemeι = D.subschemeι ≫ f := by
    change (η.hom ≫ pullback.snd f I.subschemeι) ≫ I.subschemeι = _
    rw [Category.assoc, ← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  let comparison : (Scheme.Modules.pullback g).obj L ≅
      (Scheme.Modules.pullback D.subschemeι).obj ((Scheme.Modules.pullback f).obj V) :=
    (Scheme.Modules.pullbackComp g I.subschemeι).app V ≪≫
      (Scheme.Modules.pullbackCongr square).app V ≪≫
      ((Scheme.Modules.pullbackComp D.subschemeι f).app V).symm
  let _ := invV
  let invL : Stacks.SheafOfModules.IsInvertible I.subscheme.toRingedSpace.sheaf.obj
      (structureRingSheaf I.subscheme.toRingedSpace).property L :=
    Stacks.RingedSpace.modulePullback_isInvertible I.subschemeι.toLRSHom.toShHom V
  let _ := invL
  let _ : Stacks.Ample.IsInvertibleModule I.subscheme L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp invL
  let _ : L.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  let _ : ((Scheme.Modules.pullback g).obj L).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback g L
  obtain ⟨unit, hu⟩ := isUnit_global_rank_of_ne_zero_in_field (I.subschemeι ≫ base) rank nonzero
  exact isZero_Hgroup_of_finiteLocallyFree_pullback g rank unit hu L q
    (upstairs.of_iso ((Hfunctor D.subscheme.ringCatSheaf ⊤ q).mapIso comparison))

end SemaevGeometry.StacksCohomology

#print axioms SemaevGeometry.StacksCohomology.isZero_Hgroup_of_finiteLocallyFree_idealComap
