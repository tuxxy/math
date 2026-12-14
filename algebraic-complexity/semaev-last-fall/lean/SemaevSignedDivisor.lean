module

public import SemaevMultihomogenization
public import SemaevSchemeFibre
public import SemaevCurveNegation
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Pointwise support of the signed-sum divisor

The projective resultant detects the signed sums of the given lifts, including
points above infinity. On a scheme of finite type over an algebraically closed
field these rational points determine the support of a closed subset.
-/

@[expose] public section

namespace SemaevLastFall

open scoped BigOperators

universe u

theorem recursiveSemaevZeroIffSignedFixedTarget {K : Type u} [Field K] [DecidableEq K]
    [IsAlgClosed K] {W : WeierstrassCurve.Affine K} [W.IsElliptic]
    (n : ℕ) (P : Fin (n+1) → W.Point) (Q : W.Point) :
    recursiveSemaev n W (fun i => semaevProjectivePair
      (Fin.snoc (α := fun _ => Option K) (fun i => pointAbscissa (P i)) (pointAbscissa Q) i)) = 0 ↔
      ∃ signs : Fin (n+1) → Bool, (∑ i, if signs i then -P i else P i) = Q := by
  rw [recursiveSemaevZeroIffSignedSum, signedSumZeroSnoc]
  constructor
  · rintro ⟨lifts, same, target⟩
    have chooseSign (i : Fin (n+1)) : ∃ sign : Bool, lifts i = if sign then -P i else P i := by
      rcases (pointAbscissaEqIff (lifts i) (P i)).mp (same i) with eq | eq
      · exact ⟨false, eq⟩
      · exact ⟨true, eq⟩
    choose signs chosen using chooseSign
    rw [pointAbscissaNeg, pointAbscissaEqIff] at target
    rcases target with equal | negative
    · exact ⟨signs, by simpa only [← chosen] using equal⟩
    · refine ⟨fun i => !(signs i), ?_⟩
      have flip (i : Fin (n+1)) : (if !(signs i) then -P i else P i) = -lifts i := by
        rw [chosen i]
        cases signs i <;> simp
      simp only [flip, Finset.sum_neg_distrib, negative, neg_neg]
  · rintro ⟨signs, sum⟩
    refine ⟨fun i => if signs i then -P i else P i, ?_, ?_⟩
    · intro i
      cases hi : signs i <;> simp [hi]
    · rw [sum, pointAbscissaNeg]

end SemaevLastFall

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory

universe u

variable {K : Type u} [Field K]

/-- The actual abscissa of a scheme point agrees with the abscissa used by
the signed-sum criterion, including the identity. -/
theorem weierstrassOverPointEquiv_abscissa (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) (P : W.Point) :
    (weierstrassOverPointEquiv W short₁ short₂ short₃ P).left ≫ abscissaProjection W.a₄ W.a₆ =
      lineRationalPoint (SemaevLastFall.pointAbscissa P) := by
  have abscissa : ((W.pointEquiv P : Option _).map (fun p => p.val.1)) =
      SemaevLastFall.pointAbscissa P := by cases P <;> rfl
  rw [weierstrassOverPointEquiv_left, ← abscissa]
  exact weierstrassRationalPointEquiv_abscissa W short₁ short₂ short₃ P

end SemaevGeometry.Abscissa

namespace SemaevGeometry

open AlgebraicGeometry CategoryTheory

universe u

/-- A closed subset over an algebraically closed field is determined by its
incidence with rational points. This also detects components at infinity. -/
theorem closedSupport_eq_of_rationalPoints {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    {A B : Set X} (closedA : IsClosed A) (closedB : IsClosed B)
    (agrees : ∀ x : Spec (CommRingCat.of K) ⟶ X, x ≫ f = 𝟙 _ →
      (x (IsLocalRing.closedPoint K) ∈ A ↔ x (IsLocalRing.closedPoint K) ∈ B)) :
    A = B := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have contained {U V : Set X} (closedU : IsClosed U) (closedV : IsClosed V)
      (h : ∀ x : Spec (CommRingCat.of K) ⟶ X, x ≫ f = 𝟙 _ →
        x (IsLocalRing.closedPoint K) ∈ U → x (IsLocalRing.closedPoint K) ∈ V) : U ⊆ V := by
    intro x hx
    by_contra hv
    have isLocallyClosed : IsLocallyClosed (U ∩ Vᶜ) :=
      closedU.isLocallyClosed.inter closedV.isOpen_compl.isLocallyClosed
    obtain ⟨y, hy, closedY⟩ := nonempty_inter_closedPoints (Z := U ∩ Vᶜ) ⟨x, hx, hv⟩ isLocallyClosed
    have yPoint : pointOfClosedPoint f y closedY (IsLocalRing.closedPoint K) = y :=
      pointOfClosedPoint_apply f y closedY _
    have inU : pointOfClosedPoint f y closedY (IsLocalRing.closedPoint K) ∈ U := by
      rw [yPoint]
      exact hy.1
    apply hy.2
    rw [← yPoint]
    exact h _ (pointOfClosedPoint_comp f y closedY) inU
  exact Set.Subset.antisymm
    (contained closedA closedB (fun x hx => (agrees x hx).mp))
    (contained closedB closedA (fun x hx => (agrees x hx).mpr))

/-- A rational point belongs to the support of a closed subscheme exactly
when the point morphism factors through it. -/
theorem rationalPoint_in_closedImmersion_iff {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    (ι : Y ⟶ X) [IsClosedImmersion ι]
    (p : Spec (CommRingCat.of K) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    p (IsLocalRing.closedPoint K) ∈ Set.range ι ↔
      ∃ q : Spec (CommRingCat.of K) ⟶ Y, q ≫ ι = p := by
  constructor
  · rintro ⟨y, hy⟩
    have closedP : IsClosed ({p (IsLocalRing.closedPoint K)} : Set X) :=
      (pointEquivClosedPoint f ⟨p, hp⟩).property
    have closedY : IsClosed ({y} : Set Y) := by
      have eqPreimage : (ι : Y → X) ⁻¹' {p (IsLocalRing.closedPoint K)} = {y} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        rw [← hy, ι.isClosedEmbedding.injective.eq_iff]
      rw [← eqPreimage]
      exact closedP.preimage ι.continuous
    have : LocallyOfFiniteType (ι ≫ f) := inferInstance
    refine ⟨pointOfClosedPoint (ι ≫ f) y closedY, ext_of_apply_closedPoint_eq f ?_ hp ?_⟩
    · rw [Category.assoc, pointOfClosedPoint_comp]
    · change ι (pointOfClosedPoint (ι ≫ f) y closedY (IsLocalRing.closedPoint K)) = _
      exact (congrArg (fun z : Y => ι z)
        (pointOfClosedPoint_apply (ι ≫ f) y closedY (IsLocalRing.closedPoint K))).trans hy
  · rintro ⟨q, rfl⟩
    exact ⟨q (IsLocalRing.closedPoint K), rfl⟩

end SemaevGeometry

namespace SemaevGeometry.SchemeFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators CategoryTheory.MonObj MonoidalCategory

universe u

theorem signedSumFibre_isClosedImmersion {S : Scheme.{u}} (E : Over S) [GrpObj E]
    [IsCommMonObj E] [IsSeparated E.hom] {n : ℕ} (signs : Fin n → Bool)
    (target : 𝟙_ (Over S) ⟶ E) : IsClosedImmersion (signedSumFibreι E signs target).left :=
  inferInstanceAs (IsClosedImmersion (equalizer.ι (signedSumMorphism E signs)
    (CartesianMonoidalCategory.toUnit _ ≫ target)).left)

open SemaevLastFall

section RationalSupport

variable {K : Type u} [Field K] [IsAlgClosed K]
variable (E : Over (Spec (CommRingCat.of K))) [GrpObj E] [IsCommMonObj E] [IsSeparated E.hom]

/-- Membership in the support of a signed fibre is equivalent to the
signed equation on the group of rational points. -/
theorem rationalPoint_mem_signedSumFibre {n : ℕ} [LocallyOfFiniteType (power E n).hom]
    (signs : Fin n → Bool) (Q : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ E)
    (P : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ power E n) :
    P.left (IsLocalRing.closedPoint K) ∈ Set.range (signedSumFibreι E signs Q).left ↔
      (∑ i, if signs i then -Additive.ofMul (P ≫ Pi.π (fun _ : Fin n => E) i)
        else Additive.ofMul (P ≫ Pi.π (fun _ : Fin n => E) i)) = Additive.ofMul Q := by
  have := signedSumFibre_isClosedImmersion E signs Q
  rw [rationalPoint_in_closedImmersion_iff (power E n).hom _ P.left (Over.w P)]
  have hUnit : CartesianMonoidalCategory.toUnit (𝟙_ (Over (Spec (CommRingCat.of K)))) = 𝟙 _ :=
    CartesianMonoidalCategory.toUnit_unique _ _
  rw [← show Additive.ofMul (CartesianMonoidalCategory.toUnit _ ≫ Q) = Additive.ofMul Q by
    rw [hUnit, Category.id_comp], ← factors_signedSumFibre_iff]
  constructor
  · rintro ⟨q, factors⟩
    have over : q ≫ (signedSumFibre E signs Q).hom = 𝟙 _ := by
      rw [← Over.w (signedSumFibreι E signs Q), ← Category.assoc, factors]
      exact Over.w P
    exact ⟨Over.homMk q over, Over.OverMorphism.ext factors⟩
  · rintro ⟨q, factors⟩
    exact ⟨q.left, congrArg Over.Hom.left factors⟩

/-- Once a Weierstrass presentation identifies scheme rational points and
evaluates the pulled-back homogeneous source section, its entire closed
support is the finite union of signed-sum fibres. The evaluator is tested
at all abscissas, including infinity. -/
theorem closedSupport_eq_signedSumFibres [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n : ℕ}
    [LocallyOfFiniteType (power E (n+1)).hom]
    (points : Additive ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) ≃+ W.Point)
    (Q : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ E)
    (Z : Set (power E (n+1)).left) (closedZ : IsClosed Z)
    (evaluation : ∀ P : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ power E (n+1),
      P.left (IsLocalRing.closedPoint K) ∈ Z ↔
        recursiveSemaev n W (fun i => semaevProjectivePair
          (Fin.snoc (α := fun _ => Option K)
            (fun j => pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) j))))
            (pointAbscissa (points (Additive.ofMul Q))) i)) = 0) :
    Z = ⋃ signs : Fin (n+1) → Bool, Set.range (signedSumFibreι E signs Q).left := by
  apply closedSupport_eq_of_rationalPoints (power E (n+1)).hom closedZ
  · apply isClosed_iUnion_of_finite
    intro signs
    have := signedSumFibre_isClosedImmersion E signs Q
    exact (signedSumFibreι E signs Q).left.isClosedEmbedding.isClosed_range
  · intro p over
    let P : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ power E (n+1) := Over.homMk p over
    change P.left (IsLocalRing.closedPoint K) ∈ Z ↔ _
    rw [evaluation P, recursiveSemaevZeroIffSignedFixedTarget, Set.mem_iUnion]
    apply exists_congr
    intro signs
    refine Iff.trans ?_ (rationalPoint_mem_signedSumFibre E signs Q P).symm
    let coords (j : Fin (n+1)) := Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) j)
    have eqSum : (∑ j, if signs j then -points (coords j) else points (coords j)) =
        points (∑ j, if signs j then -coords j else coords j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      cases h : signs j <;> simp_all
    change (∑ j, if signs j then -points (coords j) else points (coords j)) = points _ ↔ _
    rw [eqSum, points.injective.eq_iff]

/-- Use the actual multihomogeneous polynomial for the support comparison.
The chart representatives may be affine or reciprocal independently in
each slot. -/
theorem closedSupport_eq_signedSumFibres_of_multihomogenize [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n : ℕ}
    [LocallyOfFiniteType (power E (n+1)).hom]
    (points : Additive ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) ≃+ W.Point)
    (Q : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ E) (t : K)
    (target : pointAbscissa (points (Additive.ofMul Q)) = some t)
    (Z : Set (power E (n+1)).left) (closedZ : IsClosed Z)
    (pairs : ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ power E (n+1)) → Fin (n+1) → K × K)
    (nonzero : ∀ P i, pairs P i ≠ (0,0))
    (abscissa : ∀ P i, normalizedSemaevAbscissa (pairs P i) =
      pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) i))))
    (evaluation : ∀ P, P.left (IsLocalRing.closedPoint K) ∈ Z ↔
      MvPolynomial.eval (Sum.elim (fun i => (pairs P i).1) (fun i => (pairs P i).2))
        (multihomogenize (2^n) (recursiveSemaevAt n W t)) = 0) :
    Z = ⋃ signs : Fin (n+1) → Bool, Set.range (signedSumFibreι E signs Q).left := by
  apply closedSupport_eq_signedSumFibres E points Q Z closedZ
  intro P
  refine (evaluation P).trans ?_
  simpa only [abscissa, target] using
    (eval_multihomogenize_projective_zero_iff n W t (pairs P) (nonzero P))

/-- The support identity gives the Cartier filtration a cover while keeping
the scheme-theoretic ideal of each divisor. -/
theorem supportSet_eq_signedSumFibres_of_multihomogenize [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n : ℕ}
    [LocallyOfFiniteType (power E (n+1)).hom]
    (points : Additive ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) ≃+ W.Point)
    (Q : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ E) (t : K)
    (target : pointAbscissa (points (Additive.ofMul Q)) = some t)
    (Z : (power E (n+1)).left.IdealSheafData)
    (pairs : ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ power E (n+1)) → Fin (n+1) → K × K)
    (nonzero : ∀ P i, pairs P i ≠ (0,0))
    (abscissa : ∀ P i, normalizedSemaevAbscissa (pairs P i) =
      pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) i))))
    (evaluation : ∀ P, P.left (IsLocalRing.closedPoint K) ∈ Z.supportSet ↔
      MvPolynomial.eval (Sum.elim (fun i => (pairs P i).1) (fun i => (pairs P i).2))
        (multihomogenize (2^n) (recursiveSemaevAt n W t)) = 0) :
    Z.supportSet = ⋃ signs : Fin (n+1) → Bool, (signedSumFibreι E signs Q).left.ker.supportSet := by
  have fibreSupport (signs : Fin (n+1) → Bool) :
      (signedSumFibreι E signs Q).left.ker.supportSet = Set.range (signedSumFibreι E signs Q).left := by
    let f := (signedSumFibreι E signs Q).left
    let : IsClosedImmersion f := signedSumFibre_isClosedImmersion E signs Q
    change (f.ker.support : Set _) = Set.range f
    rw [Scheme.Hom.support_ker, f.isClosedEmbedding.isClosed_range.closure_eq]
  simp_rw [fibreSupport]
  exact closedSupport_eq_signedSumFibres_of_multihomogenize E points Q t target Z.supportSet
    Z.isClosed_supportSet pairs nonzero abscissa evaluation

end RationalSupport

end SemaevGeometry.SchemeFibre

#print axioms SemaevGeometry.SchemeFibre.supportSet_eq_signedSumFibres_of_multihomogenize
