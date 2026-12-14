module

public import Mathlib.AlgebraicGeometry.Limits
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Comp
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
public import SemaevStacksCohomology
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Product abscissa covers and trace across a base change

Use the Cartesian squares for replacing one factor at a time. The
construction works in the category of schemes over the base, so the rank
is unchanged after restriction to a divisor, even if it is nonreduced.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Morphisms
open Stacks.RingedSpace TopologicalSpace Opposite

universe u v

namespace SemaevGeometry.ProductRank

variable {C : Type u} [Category.{v} C]

private lemma isPullback_prod_snd_with_id {X Y : C} (f : X ⟶ Y) (A : C)
    [HasBinaryProduct A X] [HasBinaryProduct A Y] :
    IsPullback prod.snd (prod.map (𝟙 A) f) f prod.snd := by
  apply IsPullback.mk'
  · simp
  · intro T a b hs huv
    apply prod.hom_ext
    · simpa using congrArg (fun j => j ≫ prod.fst) huv
    · exact hs
  · intro T a b h
    refine ⟨prod.lift (b ≫ prod.fst) a, by simp, ?_⟩
    apply prod.hom_ext
    · simp
    · simpa using h

private noncomputable def finSuccProductIso [HasFiniteProducts C] (A : C) (n : ℕ) :
    (∏ᶜ fun _ : Fin (n+1) => A) ≅ A ⨯ (∏ᶜ fun _ : Fin n => A) where
  hom := prod.lift (Pi.π _ 0) (Pi.lift fun i => Pi.π _ i.succ)
  inv := Pi.lift fun i => Fin.cases prod.fst (fun j => prod.snd ≫ Pi.π _ j) i
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  inv_hom_id := by
    apply prod.hom_ext
    · simp
    · apply Pi.hom_ext
      intro i
      simp

private lemma finSuccProductIso_natural [HasFiniteProducts C] {A B : C} (f : A ⟶ B) (n : ℕ) :
    CategoryTheory.Limits.Pi.map (fun _ : Fin (n+1) => f) ≫ (finSuccProductIso B n).hom =
      (finSuccProductIso A n).hom ≫ prod.map f (CategoryTheory.Limits.Pi.map (fun _ : Fin n => f)) := by
  apply prod.hom_ext
  · simp [finSuccProductIso]
  · apply Pi.hom_ext
    intro i
    simp [finSuccProductIso]

private lemma prod_map_eq_split {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B')
    [HasBinaryProduct A B] [HasBinaryProduct A' B] [HasBinaryProduct A' B'] :
    prod.map f g = prod.map f (𝟙 B) ≫ prod.map (𝟙 A') g := by
  apply prod.hom_ext <;> simp

/-- The product over a common base multiplies the two finite locally free ranks. -/
theorem rank_prod_map {S : Scheme.{u}} {A A' B B' : Over S} (f : A ⟶ A') (g : B ⟶ B')
    (r s : ℕ) (hf : IsFiniteLocallyFreeOfRank f.left r) (hg : IsFiniteLocallyFreeOfRank g.left s) :
    IsFiniteLocallyFreeOfRank (prod.map f g).left (r*s) := by
  have : IsFiniteLocallyFreeOfRank ((Over.forget S).map f) r := by
    simpa only [Over.forget_map] using hf
  have : IsFiniteLocallyFreeOfRank ((Over.forget S).map g) s := by
    simpa only [Over.forget_map] using hg
  let f₁ := prod.map f (𝟙 B)
  let g₁ := prod.map (𝟙 A') g
  have : IsFiniteLocallyFreeOfRank f₁.left r := by
    simpa only [Over.forget_map] using IsFiniteLocallyFreeOfRank.of_isPullback (d := r)
      ((IsPullback.of_prod_fst_with_id f B).map (Over.forget S))
  have : IsFiniteLocallyFreeOfRank g₁.left s := by
    simpa only [Over.forget_map] using IsFiniteLocallyFreeOfRank.of_isPullback (d := s)
      ((isPullback_prod_snd_with_id g A').map (Over.forget S))
  rw [prod_map_eq_split]
  exact isFiniteLocallyFreeOfRank_comp f₁.left g₁.left r s

/-- The coordinatewise map on a power of a degree-`r` cover has degree `r^n`. -/
theorem rank_power_map {S : Scheme.{u}} {A B : Over S} (f : A ⟶ B) (r n : ℕ)
    (hf : IsFiniteLocallyFreeOfRank f.left r) :
    IsFiniteLocallyFreeOfRank (CategoryTheory.Limits.Pi.map (fun _ : Fin n => f)).left (r^n) := by
  induction n with
  | zero =>
    have emptyTerminal (X : Over S) : IsTerminal (∏ᶜ fun _ : Fin 0 => X) :=
      IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i => Fin.elim0 i) (by
        intro T g
        apply Pi.hom_ext
        intro i
        exact Fin.elim0 i)
    have : IsIso (CategoryTheory.Limits.Pi.map (fun _ : Fin 0 => f)) :=
      isIso_of_isTerminal (emptyTerminal A) (emptyTerminal B) _
    have : IsIso ((Over.forget S).map (CategoryTheory.Limits.Pi.map fun _ : Fin 0 => f)) :=
      inferInstance
    simpa only [pow_zero, Over.forget_map] using isFiniteLocallyFreeOfRank_one_of_isIso
      ((Over.forget S).map (CategoryTheory.Limits.Pi.map fun _ : Fin 0 => f))
  | succ n ih =>
    let F := Over.forget S
    let eA := F.mapIso (finSuccProductIso A n)
    let eB := F.mapIso (finSuccProductIso B n)
    let h := CategoryTheory.Limits.Pi.map (fun _ : Fin (n+1) => f)
    let g := prod.map f (CategoryTheory.Limits.Pi.map (fun _ : Fin n => f))
    have hsplit : h.left ≫ eB.hom = eA.hom ≫ g.left :=
      congrArg (fun x => F.map x) (finSuccProductIso_natural f n)
    have hparts : IsFiniteLocallyFreeOfRank g.left (r * r^n) := rank_prod_map f _ r _ hf ih
    have hright := isFiniteLocallyFreeOfRank_precomp eA g.left hparts
    rw [← hsplit] at hright
    have he := isFiniteLocallyFreeOfRank_postcomp eB.symm (h.left ≫ eB.hom) hright
    simpa [h, Category.assoc, pow_succ, Nat.mul_comm] using he

/-- A base change of the coordinatewise map of degree two still has rank `2^n`,
so even a nonreduced divisor inherits the split cohomology transfer. -/
theorem isZero_Hgroup_of_power_cover_pullback {K : Type u} [Field K]
    {A B : Over (Spec (.of K))} (f : A ⟶ B) (hf : IsFiniteLocallyFreeOfRank f.left 2)
    (hchar : (2 : K) ≠ 0) (n : ℕ) {Z : Scheme.{u}}
    (g : Z ⟶ (∏ᶜ fun _ : Fin n => B).left) (L : Z.Modules)
    [inv : Stacks.Ample.IsInvertibleModule Z L] (q : ℕ)
    (upstairs : IsZero (Hgroup (pullback
      (CategoryTheory.Limits.Pi.map (fun _ : Fin n => f)).left g).ringCatSheaf ⊤ q
      ((Scheme.Modules.pullback (pullback.snd
        (CategoryTheory.Limits.Pi.map (fun _ : Fin n => f)).left g)).obj L))) :
    IsZero (Hgroup Z.ringCatSheaf ⊤ q L) := by
  let h := (CategoryTheory.Limits.Pi.map (fun _ : Fin n => f)).left
  have : IsFiniteLocallyFreeOfRank h (2^n) := rank_power_map f 2 n hf
  have : IsFiniteLocallyFreeOfRank (pullback.snd h g) (2^n) :=
    IsFiniteLocallyFreeOfRank.of_isPullback (IsPullback.of_hasPullback h g)
  have hn : ((2^n : ℕ) : K) ≠ 0 := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using pow_ne_zero n hchar
  obtain ⟨e, he⟩ := SemaevGeometry.StacksCohomology.isUnit_global_rank_of_ne_zero_in_field
    (g ≫ (∏ᶜ fun _ : Fin n => B).hom) (2^n) hn
  have : Stacks.SheafOfModules.IsInvertible Z.toRingedSpace.sheaf.obj
      (structureRingSheaf Z.toRingedSpace).property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr inv
  have : L.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have : ((Scheme.Modules.pullback (pullback.snd h g)).obj L).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ L
  exact SemaevGeometry.StacksCohomology.isZero_Hgroup_of_finiteLocallyFree_pullback
    (pullback.snd h g) (2^n) e he L q upstairs

end SemaevGeometry.ProductRank

#print axioms SemaevGeometry.ProductRank.rank_prod_map
#print axioms SemaevGeometry.ProductRank.rank_power_map
#print axioms SemaevGeometry.ProductRank.isZero_Hgroup_of_power_cover_pullback
