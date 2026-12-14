module

public import SemaevStacksKernelRank
public import SemaevStacksWeierstrassGroup
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.Flat.TorsionFree
public import StacksFrontier.AlgebraicGeometry.CurveLocalRing.Basic
public import StacksFrontier.AlgebraicGeometry.GroupScheme.ZPowUnramifiedAtPoint
public import StacksFrontier.AlgebraicGeometry.GroupScheme.ZPowDegree
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.Topology.Dimension.IrreducibleDimensionOne

/-! The trace rank for prime-to-characteristic multiplication on the coefficient
curve, obtained from its finite étale geometric kernel. -/

public noncomputable section

namespace SemaevGeometry.StacksKernelRank

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open Stacks.Morphisms
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K]

local notation "Base" => Spec (CommRingCat.of K)
local notation "FieldPoint" => 𝟙_ (Over Base)

private theorem range_nontrivial_of_locallyQuasiFinite_on_curve
    {X Y : Scheme.{u}} (p : X ⟶ Base) [IsCurve K p] (f : X ⟶ Y) [LocallyQuasiFinite f] :
    (Set.range f).Nontrivial := by
  by_contra h
  rw [Set.not_nontrivial_iff] at h
  let y := f (genericPoint X)
  have hfibre : f ⁻¹' ({y} : Set Y) = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact h ⟨x, rfl⟩ ⟨genericPoint X, rfl⟩
  let e : f.fiber y ≃ₜ X :=
    (f.fiberHomeo y).trans ((Homeomorph.setCongr hfibre).trans (Homeomorph.Set.univ X))
  have dim := topologicalKrullDim_zero_of_discreteTopology (f.fiber y)
  rw [e.isHomeomorph.topologicalKrullDim_eq, IsCurve.topologicalKrullDim_eq_one (f := p)] at dim
  norm_num at dim

/-- A nonconstant self-map of a smooth curve is flat, since it injects the
target's field or discrete valuation ring into the source stalk. -/
private theorem flat_of_nonconstant_smooth_curve {X : Scheme.{u}} (p : X ⟶ Base)
    [IsCurve K p] [Smooth p] (f : X ⟶ X) (hnonconstant : (Set.range f).Nontrivial) : Flat f := by
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  have hdim := IsCurve.topologicalKrullDim_eq_one (f := p)
  let : IsDominant f := ⟨Stacks.Topology.Dimension.denseRange_of_nontrivial_of_topologicalKrullDim_eq_one
    f f.continuous hnonconstant hdim⟩
  have hinj := ((tfae_isDominant_of_isIntegral f).out 1 6).mp (inferInstance : IsDominant f)
  refine (Flat.iff_flat_stalkMap f).2 fun x => ?_
  let y := f x
  by_cases hy : IsClosed ({y} : Set X)
  · have hregular : IsRegularLocalRing (X.presheaf.stalk y) :=
      isRegularLocalRing_stalk_of_smooth_over_field p y
    let : IsDiscreteValuationRing (X.presheaf.stalk y) :=
      ((isDiscreteValuationRing_stalk_tfae_of_isCurve K p hy).out 1 3).mp hregular
    let : EuclideanDomain (X.presheaf.stalk y) :=
      IsDiscreteValuationRing.toEuclideanDomain (X.presheaf.stalk y)
    let φ := (f.stalkMap x).hom
    change φ.Flat
    let : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) := φ.toAlgebra
    change Module.Flat (X.presheaf.stalk y) (X.presheaf.stalk x)
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot,
      Module.isTorsionFree_iff_algebraMap_injective]
    simpa only [RingHom.algebraMap_toAlgebra] using hinj x
  · let Z : TopologicalSpace.IrreducibleCloseds X :=
      ⟨closure ({y} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩
    have hclosure : Z.carrier = Set.univ := by
      by_contra h
      have hs := Stacks.Topology.Dimension.properIrreducibleClosed_eq_singleton hdim Z h
        (subset_closure (show y ∈ ({y} : Set X) from rfl))
      exact hy (hs ▸ Z.isClosed')
    exact RingHom.Flat.of_isField
      (isField_stalk_of_closure_mem_irreducibleComponents X y
        (by rw [show closure ({y} : Set X) = Set.univ from hclosure];
            simp [irreducibleComponents_eq_singleton])) _

set_option backward.isDefEq.respectTransparency false in
private theorem finite_etale_nat_zpow_curve (A : Over Base) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] [IsCurve K A.hom]
    (n : ℕ) (hn : IsUnit (n : K)) :
    let f := ((𝟙 A : A ⟶ A) ^ (n : ℤ)).left
    IsFinite f ∧ Etale f := by
  let g : A ⟶ A := (𝟙 A : A ⟶ A) ^ (n : ℤ)
  let f := g.left
  let : IsProper (f ≫ A.hom) := by rw [Over.w g]; infer_instance
  let : IsProper f := IsProper.of_comp f A.hom
  let : Unramified f := ⟨fun x => by
    apply unramifiedAt_zpow_id_left_of_isUnit A n x
    let φ : CommRingCat.of K ⟶ A.left.residueField x :=
      (Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appTop ≫ A.left.presheaf.germ ⊤ x trivial ≫
        A.left.residue x
    simpa using hn.map φ.hom⟩
  let hFinite : IsFinite f := (IsFinite.iff_isProper_and_locallyQuasiFinite f).2
    ⟨inferInstance, inferInstance⟩
  have nonconstant := range_nontrivial_of_locallyQuasiFinite_on_curve A.hom f
  let : Smooth A.hom := Stacks.Groupoids.smooth_hom A
  let : Flat f := flat_of_nonconstant_smooth_curve A.hom f nonconstant
  let : FormallyUnramified f :=
    ((unramified_iff_locallyOfFiniteType_and_formallyUnramified f).mp inferInstance).2
  let : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  let : IsFinite f := hFinite
  exact ⟨hFinite, Etale.of_formallyUnramified_of_flat f⟩

variable [IsAlgClosed K]

/-- The rank is exactly the number of rational points killed by the given
prime-to-characteristic integer, and that kernel is finite. -/
theorem zpow_curve_rank_eq_card_torsion (A : Over Base) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] [IsCurve K A.hom]
    (d : ℤ) (hd : (d : K) ≠ 0) :
    let T := AddSubgroup.torsionBy (Additive (FieldPoint ⟶ A)) d
    Finite T ∧ IsFiniteLocallyFreeOfRank ((𝟙 A : A ⟶ A) ^ d).left (Nat.card T) := by
  have hnResult (n : ℕ) (hn : (n : K) ≠ 0) :=
    show Finite (AddSubgroup.torsionBy (Additive (FieldPoint ⟶ A)) (n : ℤ)) ∧
      IsFiniteLocallyFreeOfRank ((𝟙 A : A ⟶ A) ^ (n : ℤ)).left
        (Nat.card (AddSubgroup.torsionBy (Additive (FieldPoint ⟶ A)) (n : ℤ))) by
      let f := ((𝟙 A : A ⟶ A) ^ (n : ℤ)).left
      obtain ⟨hf, he⟩ := finite_etale_nat_zpow_curve A n (isUnit_iff_ne_zero.mpr hn)
      let : IsFinite f := hf
      let : Etale f := he
      let : IsFiniteLocallyFree f := Stacks.Groupoids.isFiniteLocallyFree_of_isFinite_of_flat A f
      exact zpow_rank_eq_card_torsion A (n : ℤ)
  cases d with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hd
    exact hnResult n (by simpa only [Int.cast_natCast] using hd)
  | negSucc n =>
    change ((-((n+1 : ℕ) : ℤ) : ℤ) : K) ≠ 0 at hd
    have hn : ((n+1 : ℕ) : K) ≠ 0 := by simpa only [Int.cast_neg, Int.cast_natCast, neg_ne_zero] using hd
    obtain ⟨hFin, hRank⟩ := hnResult (n+1) hn
    change Finite (AddSubgroup.torsionBy (Additive (FieldPoint ⟶ A)) (-((n+1 : ℕ) : ℤ))) ∧
      IsFiniteLocallyFreeOfRank ((𝟙 A : A ⟶ A) ^ (-((n+1 : ℕ) : ℤ))).left
        (Nat.card (AddSubgroup.torsionBy (Additive (FieldPoint ⟶ A)) (-((n+1 : ℕ) : ℤ))))
    rw [AddSubgroup.torsionBy.neg]
    exact ⟨hFin, Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id_neg A _ _ hRank⟩

/-- Prime-to-characteristic scalar multiplication has rank invertible in the
coefficient field. -/
theorem exists_zpow_curve_rank_ne_zero {p : ℕ} [Fact p.Prime] [CharP K p]
    (A : Over Base) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] [IsCurve K A.hom]
    (d : ℤ) (hd : (d : K) ≠ 0) :
    ∃ e : ℕ, IsFiniteLocallyFreeOfRank ((𝟙 A : A ⟶ A) ^ d).left e ∧ (e : K) ≠ 0 := by
  let T := AddSubgroup.torsionBy (Additive (FieldPoint ⟶ A)) d
  obtain ⟨hFin, hRank⟩ := zpow_curve_rank_eq_card_torsion A d hd
  let : Finite T := hFin
  exact ⟨Nat.card T, hRank, SemaevGeometry.SchemeFibre.card_ne_zero_of_zsmul_kills (p := p) d hd
    (fun t : T => Subtype.ext t.property)⟩

end SemaevGeometry.StacksKernelRank

namespace SemaevGeometry.Abscissa

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Stacks.Morphisms
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)

local notation "E" => curveOverBase W.a₄ W.a₆
local notation "FieldPoint" => 𝟙_ (Over (Spec (CommRingCat.of K)))

/-- Transfer the size of the Weierstrass point kernel to the rank on the concrete scheme. -/
theorem weierstrass_zpow_rank_of_card (d : ℤ) (hd : (d : K) ≠ 0) (r : ℕ)
    (hCard : Nat.card {P : W.Point // d • P = 0} = r) :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    IsFiniteLocallyFreeOfRank ((𝟙 E : E ⟶ E) ^ d).left r := by
  let := weierstrassAbelianGrpObj W short₁ short₂ short₃
  let := weierstrassAbelian_isComm W short₁ short₂ short₃
  let := weierstrassAbelian_isAbelianVariety W short₁ short₂ short₃
  let : IsCurve K (E).hom := gluedCurve_isCurve W.a₄ W.a₆
  let point := weierstrassAbelianPointAddEquiv W short₁ short₂ short₃
  let T := AddSubgroup.torsionBy (Additive (FieldPoint ⟶ E)) d
  let equiv : {P : W.Point // d • P = 0} ≃ T :=
    Equiv.subtypeEquiv point.toEquiv fun P => by
      change d • P = 0 ↔ d • point P = 0
      rw [← map_zsmul, ← map_zero point, point.injective.eq_iff]
  have hRank := (SemaevGeometry.StacksKernelRank.zpow_curve_rank_eq_card_torsion E d hd).2
  have cards : Nat.card T = r := (Nat.card_congr equiv.symm).trans hCard
  exact cards ▸ hRank

/-- The concrete coefficient curve has the rank condition needed by normalized trace. -/
theorem weierstrass_zpow_rank_ne_zero {p : ℕ} [Fact p.Prime] [CharP K p] :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    ∀ (d : ℤ), (d : K) ≠ 0 → ∃ e : ℕ,
      IsFiniteLocallyFreeOfRank ((𝟙 E : E ⟶ E) ^ d).left e ∧ (e : K) ≠ 0 := by
  let := weierstrassAbelianGrpObj W short₁ short₂ short₃
  let := weierstrassAbelian_isComm W short₁ short₂ short₃
  let := weierstrassAbelian_isAbelianVariety W short₁ short₂ short₃
  let : IsCurve K (E).hom := gluedCurve_isCurve W.a₄ W.a₆
  exact SemaevGeometry.StacksKernelRank.exists_zpow_curve_rank_ne_zero (p := p) E

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.weierstrass_zpow_rank_ne_zero
#print axioms SemaevGeometry.Abscissa.weierstrass_zpow_rank_of_card
