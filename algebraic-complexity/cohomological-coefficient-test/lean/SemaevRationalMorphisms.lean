module

public import SemaevSchemeFibre
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Rational-point extensionality

These criteria allow pointwise identities to be checked on the reduced finite
powers used for the group laws.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SemaevGeometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

local notation "SpecK" => Spec (CommRingCat.of K)

/-- Over an algebraically closed field, a morphism with a reduced locally finite
type source and separated locally finite type target is determined by its
rational points on any dense locally closed subset. -/
theorem over_hom_ext_on_rationalPoints {X Y : Over SpecK}
    [IsReduced X.left] [LocallyOfFiniteType X.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    {f g : X ⟶ Y} (U : Set X.left) (hU : IsLocallyClosed U) (hDense : Dense U)
    (agree : ∀ p : Over.mk (𝟙 SpecK) ⟶ X,
      p.left (IsLocalRing.closedPoint K) ∈ U → p ≫ f = p ≫ g) :
    f = g := by
  apply Over.OverMorphism.ext
  have _ : LocallyOfFiniteType (f.left ≫ Y.hom) := Over.w f ▸ inferInstanceAs (LocallyOfFiniteType X.hom)
  refine AlgebraicGeometry.ext_of_apply_eq Y.hom U hU hDense ?_ ((Over.w f).trans (Over.w g).symm)
  intro x hx hxClosed
  let p : Over.mk (𝟙 SpecK) ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom x hxClosed) (pointOfClosedPoint_comp X.hom x hxClosed)
  have hp : p.left (IsLocalRing.closedPoint K) = x := pointOfClosedPoint_apply X.hom x hxClosed _
  have h := congrArg (fun q : Over.mk (𝟙 SpecK) ⟶ Y => q.left (IsLocalRing.closedPoint K))
    (agree p (hp ▸ hx))
  change f.left (p.left (IsLocalRing.closedPoint K)) = g.left (p.left (IsLocalRing.closedPoint K)) at h
  simpa only [hp] using h

/-- The rational point criterion on the whole source. -/
theorem over_hom_ext_rationalPoints {X Y : Over SpecK}
    [IsReduced X.left] [LocallyOfFiniteType X.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    {f g : X ⟶ Y} (agree : ∀ p : Over.mk (𝟙 SpecK) ⟶ X, p ≫ f = p ≫ g) :
    f = g :=
  over_hom_ext_on_rationalPoints Set.univ isClosed_univ.isLocallyClosed dense_univ
    (fun p _ => agree p)


/-- An open subset of a locally finite type scheme over an algebraically
closed field is the whole scheme if it contains every rational point. -/
theorem open_eq_univ_of_covers_rationalPoints {X : Scheme.{u}} (f : X ⟶ SpecK)
    [LocallyOfFiniteType f] (U : Set X) (hU : IsOpen U)
    (covers : ∀ p : SpecK ⟶ X, p ≫ f = 𝟙 _ → p (IsLocalRing.closedPoint K) ∈ U) :
    U = Set.univ := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  obtain ⟨z, hz, hclosed⟩ :=
    nonempty_inter_closedPoints (Z := Uᶜ) ⟨x, hx⟩ hU.isClosed_compl.isLocallyClosed
  have h := covers (pointOfClosedPoint f z hclosed) (pointOfClosedPoint_comp f z hclosed)
  have eqPoint : pointOfClosedPoint f z hclosed (IsLocalRing.closedPoint K) = z :=
    pointOfClosedPoint_apply f z hclosed _
  exact hz (eqPoint ▸ h)

/-- Chart maps on a reduced scheme glue if they realize the same function on
rational points. The glued morphism realizes that function on the whole
scheme. -/
theorem exists_hom_glued_on_rationalPoints {X Y : Scheme.{u}}
    (tX : X ⟶ SpecK) (tY : Y ⟶ SpecK) [IsReduced X] [LocallyOfFiniteType tX]
    [IsSeparated tY] [LocallyOfFiniteType tY] (𝒰 : X.OpenCover)
    (f : ∀ i, 𝒰.X i ⟶ Y) (overChart : ∀ i, f i ≫ tY = 𝒰.f i ≫ tX)
    (value : ∀ p : SpecK ⟶ X, p ≫ tX = 𝟙 _ → (SpecK ⟶ Y))
    (localValue : ∀ (i) (q : SpecK ⟶ 𝒰.X i) (h : (q ≫ 𝒰.f i) ≫ tX = 𝟙 _),
      q ≫ f i = value (q ≫ 𝒰.f i) h) :
    ∃ g : X ⟶ Y, g ≫ tY = tX ∧ ∀ p (h : p ≫ tX = 𝟙 _), p ≫ g = value p h := by
  have value_eq {p q : SpecK ⟶ X} (eq : p = q) (hp : p ≫ tX = 𝟙 _) (hq : q ≫ tX = 𝟙 _) :
      value p hp = value q hq := by
    subst q
    rfl
  have compat (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ f i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ f j := by
    let U := pullback (𝒰.f i) (𝒰.f j)
    let l : U ⟶ 𝒰.X i := pullback.fst _ _
    let r : U ⟶ 𝒰.X j := pullback.snd _ _
    have cond : l ≫ 𝒰.f i = r ≫ 𝒰.f j := pullback.condition
    let tU := l ≫ 𝒰.f i ≫ tX
    have : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion (pullback.fst (𝒰.f i) (𝒰.f j)))
    have : IsReduced U := isReduced_of_isOpenImmersion (l ≫ 𝒰.f i)
    have : LocallyOfFiniteType tU := inferInstanceAs (LocallyOfFiniteType (l ≫ 𝒰.f i ≫ tX))
    have leftOver : (l ≫ f i) ≫ tY = tU := by
      rw [Category.assoc, overChart]
    have rightOver : (r ≫ f j) ≫ tY = tU := by
      rw [Category.assoc, overChart, ← Category.assoc, ← cond, Category.assoc]
    let p : Over.mk tU ⟶ Over.mk tY := Over.homMk (l ≫ f i) leftOver
    let q : Over.mk tU ⟶ Over.mk tY := Over.homMk (r ≫ f j) rightOver
    have equal : p = q := by
      have : IsReduced (Over.mk tU).left := inferInstanceAs (IsReduced U)
      have : LocallyOfFiniteType (Over.mk tU).hom := inferInstanceAs (LocallyOfFiniteType tU)
      have : IsSeparated (Over.mk tY).hom := inferInstanceAs (IsSeparated tY)
      have : LocallyOfFiniteType (Over.mk tY).hom := inferInstanceAs (LocallyOfFiniteType tY)
      apply over_hom_ext_rationalPoints
      intro s
      apply Over.OverMorphism.ext
      let z := s.left
      have hz : z ≫ tU = 𝟙 _ := Over.w s
      have zl : ((z ≫ l) ≫ 𝒰.f i) ≫ tX = 𝟙 _ := by
        simpa only [Category.assoc] using hz
      have same : (z ≫ l) ≫ 𝒰.f i = (z ≫ r) ≫ 𝒰.f j := by
        simp only [Category.assoc, cond]
      have zr : ((z ≫ r) ≫ 𝒰.f j) ≫ tX = 𝟙 _ := by
        rw [← same]
        exact zl
      have h := (localValue i (z ≫ l) zl).trans
        ((value_eq same zl zr).trans (localValue j (z ≫ r) zr).symm)
      change z ≫ (l ≫ f i) = z ≫ (r ≫ f j)
      simpa only [Category.assoc] using h
    exact congrArg Over.Hom.left equal
  let g := 𝒰.glueMorphisms f compat
  have overG : g ≫ tY = tX := by
    apply 𝒰.hom_ext
    intro i
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms]
    exact overChart i
  refine ⟨g, overG, ?_⟩
  intro p hp
  let i := 𝒰.idx (p (IsLocalRing.closedPoint K))
  have contained : Set.range p ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact 𝒰.covers _
  let q := IsOpenImmersion.lift (𝒰.f i) p contained
  have same : q ≫ 𝒰.f i = p := IsOpenImmersion.lift_fac _ _ _
  have hpq : (q ≫ 𝒰.f i) ≫ tX = 𝟙 _ := same.symm ▸ hp
  calc
    p ≫ g = q ≫ f i := by
      rw [← same, Category.assoc, Scheme.Cover.ι_glueMorphisms]
    _ = value (q ≫ 𝒰.f i) hpq := localValue i q hpq
    _ = value p hp := value_eq same hpq hp

section Powers

open SchemeFibre

omit [IsAlgClosed K] in
/-- Finite powers of a flat universally open geometrically integral scheme of
locally finite type over a field are integral. -/
theorem over_power_isIntegral (E : Over SpecK)
    [GeometricallyIntegral E.hom] [Flat E.hom] [UniversallyOpen E.hom]
    [LocallyOfFiniteType E.hom] (n : ℕ) : IsIntegral (power E n).left := by
  induction n with
  | zero =>
    let terminalIso := (CartesianMonoidalCategory.isTerminalTensorUnit (C := Over SpecK)).uniqueUpToIso
      (Over.mkIdTerminal (X := SpecK))
    let e : (power E 0).left ≅ SpecK := (Over.forget SpecK).mapIso (powerZeroIso E ≪≫ terminalIso)
    have : Nonempty (power E 0).left := Nonempty.map e.inv (inferInstance : Nonempty SpecK)
    exact isIntegral_of_isOpenImmersion e.hom
  | succ n ih =>
    have : LocallyOfFiniteType (power E n).hom :=
      power_property E @LocallyOfFiniteType inferInstance n
    have : IsLocallyNoetherian (power E n).left := LocallyOfFiniteType.isLocallyNoetherian (power E n).hom
    let e := (Over.forget SpecK).mapIso (powerSuccIso E n) ≪≫ Over.prodLeftIsoPullback E (power E n)
    have : IsIntegral (pullback E.hom (power E n).hom) := inferInstance
    have : Nonempty (power E (n+1)).left := Nonempty.map e.inv inferInstance
    exact isIntegral_of_isOpenImmersion e.hom

/-- Rational points determine a morphism whose source is a finite power. -/
theorem over_power_hom_ext_rationalPoints (E Y : Over SpecK)
    [GeometricallyIntegral E.hom] [Flat E.hom] [UniversallyOpen E.hom] [LocallyOfFiniteType E.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] {n : ℕ}
    {f g : power E n ⟶ Y} (agree : ∀ p : Over.mk (𝟙 SpecK) ⟶ power E n, p ≫ f = p ≫ g) :
    f = g := by
  have : IsIntegral (power E n).left := over_power_isIntegral E n
  have : LocallyOfFiniteType (power E n).hom := power_property E @LocallyOfFiniteType inferInstance n
  exact over_hom_ext_rationalPoints agree

end Powers

end SemaevGeometry
