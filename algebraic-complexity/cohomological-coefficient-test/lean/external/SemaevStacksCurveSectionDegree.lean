module

public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.CurveDegreeZeroScheme.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
public import StacksFrontier.AlgebraicGeometry.QuasiAffineNonvanishing.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegree
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare

/-!
# Negative-degree elliptic factors

For the diagonalized signed-component coefficient bundle, each negative
degree factor has vanishing `H⁰`. Only the elementary section-degree
inequality is needed.
-/

public section

namespace SemaevGeometry.StacksFibreVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a finite scheme over a field, the Euler characteristic of a coherent
module is the dimension of its space of global sections. -/
theorem finiteScheme_eulerCharacteristic {K : Type u} [Field K] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of K)) [IsFinite f] (L : Z.Modules) [L.IsCoherent] :
    eulerCharacteristic K f L = (Module.finrank K (cohomologyOverField K f L 0) : ℤ) := by
  have : IsAffine Z := isAffine_of_isAffineHom f
  have : L.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent L).1
  have higher (i : ℕ) (pos : 0 < i) : Module.finrank K (cohomologyOverField K f L i) = 0 := by
    have h := Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen Z L ⊤ (isAffineOpen_top Z) i pos
    have := ModuleCat.subsingleton_of_isZero ((isZero_cohomologyOverField_iff_isZero_hgroup K f L i).mpr h)
    exact Module.finrank_zero_of_subsingleton
  rw [eulerCharacteristic_eq_finsum, finsum_eq_sum_of_support_subset
    (f := fun i : ℕ => (-1 : ℤ)^i * (Module.finrank K (cohomologyOverField K f L i) : ℤ))
    (s := Finset.range 1) fun i found => ?_]
  · simp
  · by_contra hi
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hi
    simp [higher i (by omega)] at found

set_option backward.isDefEq.respectTransparency false in
/-- Express the degree of a line bundle with a regular section using the
finite zero scheme of that section. -/
theorem degree_eq_finrank_zeroScheme {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    (L : X.Modules) [hL : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (regular : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s)
    (finite : ∀ j, FiniteDimensional K (cohomologyOverField K f (SheafOfModules.unit X.ringCatSheaf) j)) :
    let I := zeroScheme X L (s.eval (op ⊤))
    @invertibleCurveDegree K _ X f _ hdim L hL =
      (Module.finrank K (cohomologyOverField K (I.subschemeι ≫ f) ((Scheme.Modules.pullback I.subschemeι).obj L) 0) : ℤ) := by
  let I := zeroScheme X L (s.eval (op ⊤))
  let j := I.subschemeι
  let M := (Scheme.Modules.pullback j).obj L
  have : Stacks.Divisors.IsEffectiveCartierDivisor I :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).mpr regular
  have : IsFinite (j ≫ f) := isFinite_divisorSubscheme K f hdim I
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (j ≫ f)
  have : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hL
  have : L.IsCoherent := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X L
  have hM : M.IsCoherent := isCoherent_pullback j L
  have hPush : ((Scheme.Modules.pushforward j).obj M).IsCoherent :=
    isCoherent_pushforward_of_isClosedImmersion j M
  have hdeg := invertibleCurveDegree_eq_eulerCharacteristic_zeroScheme_of_isFinite K f hdim L s regular finite
  exact hdeg.trans ((eulerCharacteristic_pushforward_of_isClosedImmersion K j f M hM hPush).trans
    (finiteScheme_eulerCharacteristic (j ≫ f) M))

set_option backward.isDefEq.respectTransparency false in
/-- A line bundle of negative degree on a proper integral curve has no global sections. -/
theorem isZero_cohomologyOverField_zero_of_negativeDegree {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    (negative : invertibleCurveDegree K f hdim L < 0) :
    IsZero (cohomologyOverField K f L 0) := by
  have sectionsZero (t : Γ(L, ⊤)) : t = 0 := by
    by_contra h
    let s := Stacks.SheafOfModules.sectionsOfTopOfRingSheaf L t
    have hs : s.eval (op ⊤) = t := Stacks.SheafOfModules.sectionsOfTopOfRingSheaf_eval_top L t
    have : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf
        X.ringCatSheaf.property L).mp inferInstance
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have finite (j : ℕ) :
        FiniteDimensional K (cohomologyOverField K f (SheafOfModules.unit X.ringCatSheaf) j) :=
      finiteDimensional_cohomologyOverField_of_isProper K f _ j
    have regular := isRegularSection_of_eval_top_ne_zero L s (fun zero => h (hs.symm.trans zero))
    have degree := degree_eq_finrank_zeroScheme f hdim L s regular finite
    exact (not_le_of_gt negative) (degree.symm ▸ Int.natCast_nonneg _)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro a b
  let e := cohomologyOverFieldZeroEquivSections K f L
  apply e.injective
  rw [sectionsZero (e a), sectionsZero (e b)]

/-- The same statement in the abelian-group-valued cohomology model. -/
theorem isZero_Hgroup_zero_of_negativeDegree {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    (negative : invertibleCurveDegree K f hdim L < 0) :
    IsZero (Hgroup X.ringCatSheaf ⊤ 0 L) :=
  (isZero_cohomologyOverField_iff_isZero_hgroup K f L 0).mp
    (isZero_cohomologyOverField_zero_of_negativeDegree f hdim L negative)

end SemaevGeometry.StacksFibreVanishing

#print axioms SemaevGeometry.StacksFibreVanishing.isZero_cohomologyOverField_zero_of_negativeDegree
#print axioms SemaevGeometry.StacksFibreVanishing.degree_eq_finrank_zeroScheme
#print axioms SemaevGeometry.StacksFibreVanishing.isZero_Hgroup_zero_of_negativeDegree
