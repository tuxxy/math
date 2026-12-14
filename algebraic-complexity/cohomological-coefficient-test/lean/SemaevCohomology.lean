module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Trace.Defs

/-!
# Cohomology of the signed divisor filtration

Vanishing propagates through a finite filtration using distinguished triangles
of the bounded-below derived category. For sheaf cohomology the additive
functor is global sections. The geometric inputs are the twisted component
sequences and vanishing on the individual components.
-/

public section

namespace SemaevGeometry.Cohomology

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open scoped BigOperators

universe u v w

section ExactSequence

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]

private noncomputable def singleTrianglePlus {S : ShortComplex C} (h : S.ShortExact) :
    Triangle (DerivedCategory.Plus C) := by
  let I := DerivedCategory.Plus.ι (C := C)
  let single := DerivedCategory.Plus.singleFunctor C 0
  let e := DerivedCategory.Plus.singleFunctorιIso C 0
  exact Triangle.mk (single.map S.f) (single.map S.g) (I.preimage
    ((e.app S.X₃).hom ≫ h.singleδ ≫ (e.app S.X₁).inv⟦(1 : ℤ)⟧' ≫
      (I.commShiftIso (1 : ℤ)).inv.app (single.obj S.X₁)))

private theorem singleTrianglePlus_distinguished {S : ShortComplex C} (h : S.ShortExact) :
    singleTrianglePlus h ∈ distTriang (DerivedCategory.Plus C) := by
  change (DerivedCategory.Plus.ι (C := C)).mapTriangle.obj (singleTrianglePlus h) ∈
    distTriang (DerivedCategory C)
  refine isomorphic_distinguished _ h.singleTriangle_distinguished _ ?_
  let I := DerivedCategory.Plus.ι (C := C)
  let single := DerivedCategory.Plus.singleFunctor C 0
  let e := DerivedCategory.Plus.singleFunctorιIso C 0
  refine Triangle.isoMk _ _ (e.app S.X₁) (e.app S.X₂) (e.app S.X₃) ?_ ?_ ?_
  · exact e.hom.naturality S.f
  · exact e.hom.naturality S.g
  · let x := single.obj S.X₁
    let y := single.obj S.X₃
    let δ : I.obj y ⟶ I.obj (x⟦(1 : ℤ)⟧) :=
      (e.app S.X₃).hom ≫ h.singleδ ≫ (e.app S.X₁).inv⟦(1 : ℤ)⟧' ≫
        (I.commShiftIso (1 : ℤ)).inv.app x
    change (I.map (I.preimage δ) ≫ (I.commShiftIso (1 : ℤ)).hom.app x) ≫
      (e.app S.X₁).hom⟦(1 : ℤ)⟧' = (e.app S.X₃).hom ≫ h.singleδ
    rw [Functor.map_preimage]
    dsimp only [δ]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id]
    rw [(shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id, Category.comp_id]

variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

/-- The cohomology object of a single input under the actual bounded-below
right derived functor, in the indicated integer degree. -/
noncomputable def rightCohomology (n : ℤ) : C ⥤ D :=
  DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor D n

/-- Vanishing at the ends of a short exact sequence forces vanishing in the
middle. This uses the actual derived functor and its long exact sequence. -/
theorem isZero_rightCohomology_of_shortExact (n : ℤ) {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : IsZero ((rightCohomology F n).obj S.X₁))
    (h₃ : IsZero ((rightCohomology F n).obj S.X₃)) :
    IsZero ((rightCohomology F n).obj S.X₂) := by
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n
  have hExact := H.map_distinguished_exact _ (singleTrianglePlus_distinguished hS)
  exact hExact.isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- The preceding cohomology of the quotient controls injectivity of the
cohomology map of the inclusion. In the coefficient test the inclusion is
multiplication by the multihomogeneous section and the quotient is the
twisted structure sheaf of its zero divisor. -/
theorem mono_rightCohomology_of_previous_quotient_isZero (n : ℤ) {S : ShortComplex C}
    (hS : S.ShortExact) (h : IsZero ((rightCohomology F (n-1)).obj S.X₃)) :
    Mono ((rightCohomology F n).map S.f) := by
  let I : DerivedCategory.Plus C ⥤ DerivedCategory D :=
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := I.mapTriangle.obj (singleTrianglePlus hS)
  have hT : T ∈ distTriang (DerivedCategory D) :=
    I.map_distinguished _ (singleTrianglePlus_distinguished hS)
  change Mono ((DerivedCategory.homologyFunctor D n).map T.mor₁)
  apply (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (n-1) n (by omega)).2
  exact h.eq_of_src _ _

/-- Insert the components one at a time. Each exact step has the new layer
on the left and the previous thickening on the right. This works in any
degree, so it applies in particular to all degrees below the fibre dimension. -/
theorem isZero_rightCohomology_of_filtration (n : ℤ) (layers stages : ℕ → C) (N : ℕ)
    (zeroStage : IsZero ((rightCohomology F n).obj (stages 0)))
    (zeroLayers : ∀ i < N, IsZero ((rightCohomology F n).obj (layers i)))
    (step : ∀ i < N, ∃ S : ShortComplex C, S.ShortExact ∧
      S.X₁ = layers i ∧ S.X₂ = stages (i+1) ∧ S.X₃ = stages i) :
    IsZero ((rightCohomology F n).obj (stages N)) := by
  suffices h : ∀ i ≤ N, IsZero ((rightCohomology F n).obj (stages i)) from h N le_rfl
  intro i hi
  induction i with
  | zero => exact zeroStage
  | succ i ih =>
    obtain ⟨S, hS, h₁, h₂, h₃⟩ := step i hi
    rw [← h₂]
    apply isZero_rightCohomology_of_shortExact F n hS
    · rw [h₁]
      exact zeroLayers i hi
    · rw [h₃]
      exact ih (Nat.le_of_succ_le hi)

end ExactSequence

section TraceTransfer

variable {C : Type*} [Category C] {D : Type*} [Category D] [HasZeroMorphisms D]

/-- A split pullback such as the one supplied by normalized trace transfers
vanishing of a cohomology functor from the pulled-back object. -/
theorem isZero_obj_of_retract (F : C ⥤ D) {X Y : C} (pullback : X ⟶ Y)
    (normalizedTrace : Y ⟶ X) (split : pullback ≫ normalizedTrace = 𝟙 X)
    (vanishes : IsZero (F.obj Y)) : IsZero (F.obj X) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← F.map_id, ← split, F.map_comp, vanishes.eq_of_tgt (F.map pullback) 0, zero_comp]

/-- Select a pullback beyond the Serre threshold from the progression
`n = 1 + step*n₀`. For the finite-field application `step` is the
characteristic times a common order of the torsion twists. -/
theorem isZero_obj_of_large_power_retracts (F : C ⥤ D) (X : C) (twist : ℕ → C)
    (threshold step : ℕ) (positive : 0 < step)
    (serre : ∀ d ≥ threshold, IsZero (F.obj (twist d)))
    (splitPullback : ∀ j, ∃ (pullback : X ⟶ twist ((1 + step*j)^2))
      (normalizedTrace : twist ((1 + step*j)^2) ⟶ X), pullback ≫ normalizedTrace = 𝟙 X) :
    IsZero (F.obj X) := by
  obtain ⟨pullback, normalizedTrace, split⟩ := splitPullback threshold
  apply isZero_obj_of_retract F pullback normalizedTrace split
  apply serre
  calc
    threshold ≤ step*threshold := Nat.le_mul_of_pos_left _ positive
    _ ≤ 1 + step*threshold := by omega
    _ ≤ (1 + step*threshold)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)

/-- A torsion class of order dividing `order` is fixed by the powers in the
chosen progression, including when its order is divisible by the characteristic. -/
theorem torsion_pow_progression {M : Type*} [Monoid M] (L : M) {order : ℕ}
    (torsion : L^order = 1) (p j : ℕ) : L^(1 + p*order*j) = L := by
  rw [show p*order*j = order*(p*j) by ac_rfl, pow_add, pow_one, pow_mul, torsion, one_pow, mul_one]

/-- The two exponents in the cube formula for the pullback of a line bundle
by `n = 1 + 2*p*order*j` are `n*(u+1)` and `n*u`, where `u = p*order*j`.
If inversion changes the line bundle by a torsion class killed by `order`,
the second exponent kills that change and the sum of exponents is `n²`. -/
theorem cube_power_of_torsion_twist {G : Type*} [AddCommGroup G] (L Lopp : G) {order : ℕ}
    (torsion : order • (Lopp - L) = 0) (p j : ℕ) :
    let u := p*order*j
    let n := 1 + 2*u
    (n*(u+1)) • L + (n*u) • Lopp = (n^2) • L := by
  let u := p*order*j
  let n := 1 + 2*u
  change (n*(u+1)) • L + (n*u) • Lopp = (n^2) • L
  have kill : (n*u) • (Lopp - L) = 0 := by
    rw [show n*u = (n*p*j)*order by dsimp only [u]; ac_rfl, mul_nsmul', torsion, nsmul_zero]
  have opp : (n*u) • Lopp = (n*u) • L := by
    have h := kill
    rw [smul_sub, sub_eq_zero] at h
    exact h
  rw [opp, ← add_nsmul, show n*(u+1)+n*u = n^2 by dsimp only [n]; ring]

/-- Every multiplication map in the progression is of index prime to the
characteristic. Its index even has image `1` in the coefficient ring. -/
theorem progression_cast_eq_one {R : Type*} [Semiring R] {p : ℕ} [CharP R p]
    (order j : ℕ) : ((1 + p*order*j : ℕ) : R) = 1 := by
  simp [Nat.cast_add, Nat.cast_mul]

/-- The degree of multiplication by the chosen index on an abelian variety
also has scalar image `1`, so the trace needs no scalar normalization. -/
theorem progression_degree_cast_eq_one {R : Type*} [Semiring R] {p : ℕ} [CharP R p]
    (order j dimension : ℕ) : (((1 + p*order*j)^(2*dimension) : ℕ) : R) = 1 := by
  rw [Nat.cast_pow, progression_cast_eq_one order j, one_pow]

end TraceTransfer

section TranslatedPullbacks

open scoped CategoryTheory.MonObj MonoidalCategory

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- A translated homomorphism of internal commutative groups, considered as
an ordinary morphism, commutes with multiplication by every index fixing the
translation point. This holds for the actual morphisms of group schemes over
a field, and lets each translated line factor use only the symmetric power
formula for the origin line bundle on the elliptic curve. -/
theorem powerMap_commutes_with_translate {A B : C} [MonObj A] [MonObj B] [IsCommMonObj B]
    (f : A ⟶ B) [IsMonHom f] (c : 𝟙_ C ⟶ B) {n : ℕ} (fixes : c^n = c) :
    ((𝟙 A : A ⟶ A)^n) ≫ (f * (CartesianMonoidalCategory.toUnit A ≫ c)) =
      (f * (CartesianMonoidalCategory.toUnit A ≫ c)) ≫ ((𝟙 B : B ⟶ B)^n) := by
  let u := CartesianMonoidalCategory.toUnit A
  have hu : ((𝟙 A : A ⟶ A)^n) ≫ u = u := CartesianMonoidalCategory.toUnit_unique _ _
  change ((𝟙 A : A ⟶ A)^n) ≫ (f * (u ≫ c)) = (f * (u ≫ c)) ≫ ((𝟙 B : B ⟶ B)^n)
  rw [MonObj.comp_mul, MonObj.pow_comp, Category.id_comp, ← Category.assoc, hu,
    MonObj.comp_pow, Category.comp_id, mul_pow, ← MonObj.comp_pow c n u, fixes]

/-- An index progression fixing a torsion translation gives commuting
translated maps for every member of the progression. -/
theorem progression_powerMap_commutes_with_translate {A B : C}
    [MonObj A] [MonObj B] [IsCommMonObj B] (f : A ⟶ B) [IsMonHom f]
    (c : 𝟙_ C ⟶ B) {order : ℕ} (torsion : c^order = 1) (p j : ℕ) :
    let n := 1 + p*order*j
    ((𝟙 A : A ⟶ A)^n) ≫ (f * (CartesianMonoidalCategory.toUnit A ≫ c)) =
      (f * (CartesianMonoidalCategory.toUnit A ≫ c)) ≫ ((𝟙 B : B ⟶ B)^n) :=
  powerMap_commutes_with_translate f c (torsion_pow_progression c torsion p j)

end TranslatedPullbacks

section TraceWithCoefficients

open scoped TensorProduct

variable {R S M I : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Fintype I]

/-- On a finite free affine chart, trace on coefficients sends `s ⊗ m` to
`trace(s) • m`. If the rank has scalar image one, this trace retracts the
coefficient inclusion for every module. -/
theorem finiteFree_trace_retracts_coefficient_inclusion (basis : Module.Basis I R S)
    (degreeOne : (Fintype.card I : R) = 1) :
    ((TensorProduct.lid R M).toLinearMap.comp ((Algebra.trace R S).rTensor M)).comp
        ((TensorProduct.mk R S M) 1) = LinearMap.id := by
  have traceOne : Algebra.trace R S 1 = 1 := by
    rw [← map_one (algebraMap R S), Algebra.trace_algebraMap_of_basis basis, nsmul_eq_mul,
      degreeOne, mul_one]
  ext m
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, traceOne, one_smul, LinearMap.id_apply]

end TraceWithCoefficients

section FiniteFieldTorsion

open WeierstrassCurve

/-- Over a finite field, every Weierstrass point over an algebraic extension
has finite additive order. Its two affine coordinates generate a finite
intermediate field, and the point descends to the finite group over it. -/
theorem point_torsion_over_finite_field {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsIntegral F K] [DecidableEq K] (W : Affine F)
    (P : (Affine.baseChange W K).Point) : ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  classical
  cases P with
  | zero => exact ⟨1, by decide, nsmul_zero _⟩
  | some x y h =>
    let L := IntermediateField.adjoin F ({x, y} : Set K)
    let xL : L := ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩
    let yL : L := ⟨y, IntermediateField.subset_adjoin F _ (by simp)⟩
    let _ : Finite ({x, y} : Set K) := ((Set.finite_singleton y).insert x).to_subtype
    let _ : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
      (fun z _ => Algebra.IsIntegral.isIntegral z)
    let _ : Finite L := Module.finite_of_finite F
    let incl : L →ₐ[F] K := L.val
    let hL : (Affine.baseChange W L).Nonsingular xL yL :=
      (W.baseChange_nonsingular incl.injective _ _).mp h
    let Q : (Affine.baseChange W L).Point := .some xL yL hL
    let pointMap : (Affine.baseChange W L).Point →+ (Affine.baseChange W K).Point :=
      Affine.Point.map (W' := W) incl
    let coordinates : (Affine.baseChange W L).Point → Option (L × L)
      | .zero => none
      | .some a b _ => some (a, b)
    have finite : Finite (Affine.baseChange W L).Point :=
      Finite.of_injective coordinates (by
        intro z z' hz
        cases z <;> cases z' <;> simp [coordinates] at hz ⊢
        exact hz)
    let _ := finite
    let n := Nat.card (Affine.baseChange W L).Point
    refine ⟨n, Nat.card_pos, ?_⟩
    change n • pointMap Q = 0
    rw [← map_nsmul, show n • Q = 0 from card_nsmul_eq_zero', map_zero]

/-- Finitely many torsion classes admit a common positive period, without
requiring the individual orders to be prime to the characteristic. -/
theorem finite_common_torsion_period {G I : Type*} [AddCommGroup G] [Fintype I]
    (points : I → G) (torsion : ∀ i, ∃ n : ℕ, 0 < n ∧ n • points i = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, n • points i = 0 := by
  classical
  choose orders hpositive hkill using torsion
  refine ⟨∏ i, orders i, Finset.prod_pos (fun i _ => hpositive i), ?_⟩
  intro i
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem orders (Finset.mem_univ i)
  rw [hm]
  calc
    (orders i * m) • points i = m • (orders i • points i) := by
      rw [← mul_nsmul, mul_comm]
    _ = 0 := by rw [hkill i, nsmul_zero]

end FiniteFieldTorsion

section ClosedFibres

open AlgebraicGeometry

/-- A fibrewise property defining an open locus on a scheme locally of finite
type over an algebraically closed field can be checked on rational points.
This is the reduction used with the open concentration locus of a perfect
complex, so the finite-field torsion argument only has to handle closed
fibres. -/
theorem open_eq_univ_of_contains_rational_points {X : Scheme.{u}} {K : Type u}
    [Field K] [IsAlgClosed K] (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    (U : Set X) (hU : IsOpen U)
    (rational : ∀ a : Spec (CommRingCat.of K) ⟶ X, a ≫ f = 𝟙 _ →
      a (IsLocalRing.closedPoint K) ∈ U) : U = Set.univ := by
  have := LocallyOfFiniteType.jacobsonSpace f
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  obtain ⟨y, hy, hyclosed⟩ :=
    nonempty_inter_closedPoints (Z := Uᶜ) ⟨x, hx⟩ hU.isClosed_compl.isLocallyClosed
  have h := rational (pointOfClosedPoint f y hyclosed) (pointOfClosedPoint_comp f y hyclosed)
  have pointEq : pointOfClosedPoint f y hyclosed (IsLocalRing.closedPoint K) = y :=
    pointOfClosedPoint_apply f y hyclosed _
  exact hy (pointEq ▸ h)

end ClosedFibres

end SemaevGeometry.Cohomology
