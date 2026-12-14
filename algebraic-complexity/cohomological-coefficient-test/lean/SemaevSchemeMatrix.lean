module

public import SemaevSchemeFibre
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Integer matrix maps on powers of a commutative group scheme

The integer congruence in the polarization argument defines an actual
morphism of products. Its adjugate gives multiplication by the determinant
as a composite in both orders.
-/

public section

namespace SemaevGeometry.SchemeFibre

open CategoryTheory CategoryTheory.Limits Matrix
open scoped BigOperators CategoryTheory.MonObj MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
variable (G : C) [GrpObj G] [IsCommMonObj G]

/-- The map on powers of a commutative group represented by an integer matrix. -/
noncomputable def matrixMorphism {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    power G n ⟶ power G m :=
  Pi.lift fun i => Additive.toMul
    (∑ j, A i j • Additive.ofMul (Pi.π (fun _ : Fin n => G) j))

@[reassoc]
theorem matrixMorphism_π {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    matrixMorphism G A ≫ Pi.π (fun _ : Fin m => G) i =
      Additive.toMul (∑ j, A i j • Additive.ofMul (Pi.π (fun _ : Fin n => G) j)) :=
  by simp [matrixMorphism]

/-- Precomposition of a matrix map acts on tuples over every test object. -/
theorem matrixMorphism_coordinates {T : C} {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (f : T ⟶ power G n) (i : Fin m) :
    Additive.ofMul (f ≫ matrixMorphism G A ≫ Pi.π (fun _ : Fin m => G) i) =
      ∑ j, A i j • Additive.ofMul (f ≫ Pi.π (fun _ : Fin n => G) j) := by
  rw [matrixMorphism_π]
  let comp : Additive (power G n ⟶ G) →+ Additive (T ⟶ G) :=
    ((yonedaGrpObj G).map f.op).hom.toAdditive
  change comp (∑ j, A i j • Additive.ofMul (Pi.π (fun _ : Fin n => G) j)) = _
  simp only [map_sum, map_zsmul]
  rfl

/-- Composition of group morphisms corresponds to integer matrix multiplication. -/
theorem matrixMorphism_comp {l m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin l) (Fin m) ℤ) :
    matrixMorphism G A ≫ matrixMorphism G B = matrixMorphism G (B * A) := by
  apply Pi.hom_ext
  intro i
  apply Additive.ofMul.injective
  rw [Category.assoc, matrixMorphism_coordinates, matrixMorphism_π]
  change (∑ j, B i j • Additive.ofMul (matrixMorphism G A ≫ Pi.π (fun _ : Fin m => G) j)) =
    ∑ k, (B * A) i k • Additive.ofMul (Pi.π (fun _ : Fin n => G) k)
  simp only [matrixMorphism_π, ofMul_toMul, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- A scalar matrix acts by multiplication by that scalar on each factor. -/
@[reassoc]
theorem matrixMorphism_scalar_π (n : ℕ) (d : ℤ) (i : Fin n) :
    matrixMorphism G (d • (1 : Matrix (Fin n) (Fin n) ℤ)) ≫ Pi.π (fun _ : Fin n => G) i =
      Additive.toMul (d • Additive.ofMul (Pi.π (fun _ : Fin n => G) i)) := by
  rw [matrixMorphism_π]
  congr 1
  simp [Matrix.one_apply]

/-- The scalar matrix map is the product of integer multiplication on the
individual factors, with the same group-operation convention. -/
theorem matrixMorphism_scalar (n : ℕ) (d : ℤ) :
    matrixMorphism G (d • (1 : Matrix (Fin n) (Fin n) ℤ)) =
      CategoryTheory.Limits.Pi.map (fun _ : Fin n => (𝟙 G : G ⟶ G) ^ d) := by
  apply Pi.hom_ext
  intro i
  rw [matrixMorphism_scalar_π, CategoryTheory.Limits.Pi.map_π]
  let p := Pi.π (fun _ : Fin n => G) i
  let comp : Additive (G ⟶ G) →+ Additive (power G n ⟶ G) :=
    ((yonedaGrpObj G).map p.op).hom.toAdditive
  apply Additive.ofMul.injective
  rw [ofMul_toMul]
  change d • Additive.ofMul p = comp (d • Additive.ofMul (𝟙 G))
  rw [map_zsmul]
  change d • Additive.ofMul p = d • Additive.ofMul (p ≫ 𝟙 G)
  rw [Category.comp_id]

/-- The matrix and its adjugate compose both ways to scalar multiplication. -/
theorem matrixMorphism_adjugate (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixMorphism G A ≫ matrixMorphism G A.adjugate =
      matrixMorphism G (A.det • (1 : Matrix (Fin n) (Fin n) ℤ)) ∧
    matrixMorphism G A.adjugate ≫ matrixMorphism G A =
      matrixMorphism G (A.det • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  constructor
  · rw [matrixMorphism_comp, Matrix.adjugate_mul]
  · rw [matrixMorphism_comp, Matrix.mul_adjugate]

/-- An integer row on a power followed by translation by a point. -/
@[expose] noncomputable def affinePowerRow {n : ℕ} (row : Fin n → ℤ)
    (target : 𝟙_ C ⟶ G) : power G n ⟶ G :=
  Additive.toMul ((∑ i, row i • Additive.ofMul (Pi.π (fun _ : Fin n => G) i)) +
    Additive.ofMul (CartesianMonoidalCategory.toUnit (power G n) ≫ target))

section SignedFibreRows

variable [HasFiniteLimits C]

/-- Subtract the specified target after taking a signed sum. -/
@[expose] noncomputable def signedSumDifference {n : ℕ} (signs : Fin n → Bool)
    (target : 𝟙_ C ⟶ G) : power G n ⟶ G :=
  signedSumMorphism G signs * (CartesianMonoidalCategory.toUnit (power G n) ≫ target)⁻¹

omit [HasFiniteLimits C] in
theorem signedSumDifference_comp {n : ℕ} (signs : Fin n → Bool) (target : 𝟙_ C ⟶ G)
    {T : C} (f : T ⟶ power G n) :
    Additive.ofMul (f ≫ signedSumDifference G signs target) =
      (∑ i, signedCoefficient (signs i) • Additive.ofMul (f ≫ Pi.π (fun _ : Fin n => G) i)) -
        Additive.ofMul (CartesianMonoidalCategory.toUnit T ≫ target) := by
  rw [signedSumDifference, MonObj.comp_mul, GrpObj.comp_inv,
    CartesianMonoidalCategory.comp_toUnit_assoc, ofMul_mul, ofMul_inv, sub_eq_add_neg,
    signedSumMorphism_comp]
  simp only [signedCoefficient_zsmul]

/-- Coefficients of an earlier signed sum on the normalized component. -/
@[expose] def priorSignedRow {n : ℕ} (signs previous : Fin (n+1) → Bool) (i : Fin n) : ℤ :=
  signedCoefficient (previous i.succ) * signedCoefficient (signs i.succ) -
    signedCoefficient (previous 0) * signedCoefficient (signs 0)

/-- On the normalized component the signed head coordinate is the current target minus the
sum of the free coordinates. This is the row for the eliminated exterior coordinate. -/
theorem normalizedSignedFibre_head_affine {n : ℕ} (signs : Fin (n+1) → Bool)
    (target : 𝟙_ C ⟶ G) :
    ((normalizedSignedFibreIso G signs target).hom ≫ signedSumFibreι G signs target ≫
      Pi.π (fun _ : Fin (n+1) => G) 0) ^ signedCoefficient (signs 0) =
      affinePowerRow G (fun _ : Fin n => -1) target := by
  apply Additive.ofMul.injective
  change signedCoefficient (signs 0) • Additive.ofMul
    ((normalizedSignedFibreIso G signs target).hom ≫ signedSumFibreι G signs target ≫
      Pi.π (fun _ : Fin (n+1) => G) 0) = _
  rw [normalizedSignedFibre_head, affinePowerRow, ofMul_toMul]
  simp only [neg_one_zsmul, Finset.sum_neg_distrib]
  cases signs 0 <;> simp [signedCoefficient, sub_eq_add_neg, add_comm]

/-- On the normalized component each signed tail coordinate is its corresponding free
coordinate. -/
theorem normalizedSignedFibre_tail_affine {n : ℕ} (signs : Fin (n+1) → Bool)
    (target : 𝟙_ C ⟶ G) (i : Fin n) :
    ((normalizedSignedFibreIso G signs target).hom ≫ signedSumFibreι G signs target ≫
      Pi.π (fun _ : Fin (n+1) => G) i.succ) ^ signedCoefficient (signs i.succ) =
      affinePowerRow G (fun j : Fin n => if i = j then 1 else 0) 1 := by
  apply Additive.ofMul.injective
  change signedCoefficient (signs i.succ) • Additive.ofMul
    ((normalizedSignedFibreIso G signs target).hom ≫ signedSumFibreι G signs target ≫
      Pi.π (fun _ : Fin (n+1) => G) i.succ) = _
  rw [normalizedSignedFibre_tail, affinePowerRow, ofMul_toMul, MonObj.comp_one]
  cases signs i.succ <;> simp [signedCoefficient, ite_smul]

/-- The pullback of the earlier point equation to the normalized component is an affine
row with a rational translate determined by both targets. -/
theorem normalizedSignedFibre_prior_affine {n : ℕ} (signs previous : Fin (n+1) → Bool)
    (target priorTarget : 𝟙_ C ⟶ G) :
    (normalizedSignedFibreIso G signs target).hom ≫ signedSumFibreι G signs target ≫
      signedSumDifference G previous priorTarget =
    affinePowerRow G (priorSignedRow signs previous)
      (target ^ (signedCoefficient (previous 0) * signedCoefficient (signs 0)) * priorTarget⁻¹) := by
  let f := (normalizedSignedFibreIso G signs target).hom ≫ signedSumFibreι G signs target
  rw [← Category.assoc]
  change f ≫ signedSumDifference G previous priorTarget = _
  rw [signedSumDifference, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc,
    CartesianMonoidalCategory.comp_toUnit_assoc, affinePowerRow, MonObj.comp_mul,
    GrpObj.comp_zpow, GrpObj.comp_inv]
  apply Additive.ofMul.injective
  simp only [ofMul_toMul, ofMul_mul, ofMul_inv, ofMul_zpow,
    normalizedSignedFibre_signedRow, priorSignedRow, add_assoc]

/-- The scheme-theoretic signed fibre is the pullback of the origin along the
target-subtracted signed sum. -/
theorem signedSumFibre_isPullback_origin {n : ℕ} (signs : Fin n → Bool)
    (target : 𝟙_ C ⟶ G) :
    IsPullback (signedSumFibreι G signs target)
      (CartesianMonoidalCategory.toUnit (signedSumFibre G signs target))
      (signedSumDifference G signs target) (1 : 𝟙_ C ⟶ G) := by
  have criterion {T : C} (f : T ⟶ power G n) :
      (∃ x : T ⟶ signedSumFibre G signs target, x ≫ signedSumFibreι G signs target = f) ↔
        f ≫ signedSumDifference G signs target = (1 : T ⟶ G) := by
    rw [factors_signedSumFibre_iff, ← signedSumMorphism_comp, signedSumDifference,
      MonObj.comp_mul, GrpObj.comp_inv, CartesianMonoidalCategory.comp_toUnit_assoc,
      mul_inv_eq_one]
    exact Additive.ofMul.injective.eq_iff
  have comm : signedSumFibreι G signs target ≫ signedSumDifference G signs target =
      CartesianMonoidalCategory.toUnit (signedSumFibre G signs target) ≫ (1 : 𝟙_ C ⟶ G) := by
    rw [MonObj.comp_one]
    exact (criterion _).mp ⟨𝟙 _, Category.id_comp _⟩
  let liftExists (s : PullbackCone (signedSumDifference G signs target) (1 : 𝟙_ C ⟶ G)) :=
    (criterion s.fst).mpr (s.condition.trans (MonObj.comp_one s.snd))
  refine IsPullback.of_isLimit' ⟨comm⟩
    (PullbackCone.IsLimit.mk comm (fun s => (liftExists s).choose) (fun s => (liftExists s).choose_spec)
      (fun _ => CartesianMonoidalCategory.toUnit_unique _ _) ?_)
  intro s m hm _
  exact (cancel_mono (signedSumFibreι G signs target)).mp (hm.trans (liftExists s).choose_spec.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The target-subtracted sum is the first projection in coordinates given by the sum and
the original tail. -/
noncomputable def signedSumDifferenceIsoProduct {n : ℕ} (signs : Fin (n+1) → Bool)
    (target : 𝟙_ C ⟶ G) : power G (n+1) ≅ G ⨯ power G n := by
  let tail : power G (n+1) ⟶ power G n :=
    Pi.lift fun i : Fin n => Pi.π (fun _ : Fin (n+1) => G) i.succ
  let f : power G (n+1) ⟶ G ⨯ power G n := prod.lift (signedSumDifference G signs target) tail
  have fstF : f ≫ prod.fst = signedSumDifference G signs target := prod.lift_fst _ _
  have sndF : f ≫ prod.snd = tail := prod.lift_snd _ _
  have eqTail {T : C} (a : T ⟶ power G (n+1)) (i : Fin n) :
      a ≫ tail ≫ Pi.π (fun _ : Fin n => G) i = a ≫ Pi.π (fun _ : Fin (n+1) => G) i.succ := by
    simp [tail]
  have head {T : C} (p : T ⟶ power G (n+1)) :
      signedCoefficient (signs 0) • Additive.ofMul (p ≫ Pi.π (fun _ : Fin (n+1) => G) 0) =
        Additive.ofMul (p ≫ f ≫ prod.fst) +
          Additive.ofMul (CartesianMonoidalCategory.toUnit T ≫ target) -
          ∑ i : Fin n, signedCoefficient (signs i.succ) •
            Additive.ofMul (p ≫ tail ≫ Pi.π (fun _ : Fin n => G) i) := by
    rw [fstF, signedSumDifference_comp,
      Fin.sum_univ_succ, sub_add_cancel]
    simp only [eqTail, add_sub_cancel_right]
  have iso : IsIso f := by
    apply isIso_of_yoneda_map_bijective
    intro T
    change Function.Bijective (fun p : T ⟶ power G (n+1) => p ≫ f)
    constructor
    · intro p q h
      change p ≫ f = q ≫ f at h
      have sameTail : p ≫ tail = q ≫ tail := by
        simpa only [Category.assoc, sndF] using
          congrArg (fun g => g ≫ prod.snd) h
      apply Pi.hom_ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hp := head p
        have hq := head q
        rw [← Category.assoc p f, h] at hp
        simp_rw [← Category.assoc p tail, sameTail] at hp
        have hhead := hp.trans (by simpa only [Category.assoc] using hq.symm)
        apply Additive.ofMul.injective
        cases hsign : signs 0 <;> simpa [signedCoefficient, hsign] using hhead
      · rw [← eqTail p j, ← eqTail q j, ← Category.assoc p tail, sameTail, Category.assoc]
    · intro p
      let other := ∑ i : Fin n, signedCoefficient (signs i.succ) •
        Additive.ofMul (p ≫ prod.snd ≫ Pi.π (fun _ : Fin n => G) i)
      let a := Additive.ofMul (p ≫ prod.fst) +
        Additive.ofMul (CartesianMonoidalCategory.toUnit T ≫ target) - other
      let q : T ⟶ power G (n+1) := Pi.lift (Fin.cases
        (Additive.toMul (signedCoefficient (signs 0) • a))
        (fun i => p ≫ prod.snd ≫ Pi.π (fun _ : Fin n => G) i))
      have q0 : q ≫ Pi.π (fun _ : Fin (n+1) => G) 0 =
        Additive.toMul (signedCoefficient (signs 0) • a) := by simp [q]
      have qtail (i : Fin n) : q ≫ Pi.π (fun _ : Fin (n+1) => G) i.succ =
          p ≫ prod.snd ≫ Pi.π (fun _ : Fin n => G) i := by simp [q]
      refine ⟨q, prod.hom_ext ?_ ?_⟩
      · rw [Category.assoc, fstF]
        apply Additive.ofMul.injective
        rw [signedSumDifference_comp, Fin.sum_univ_succ, q0, ofMul_toMul]
        simp only [qtail]
        change signedCoefficient (signs 0) • (signedCoefficient (signs 0) • a) + other - _ = _
        have ha : signedCoefficient (signs 0) • (signedCoefficient (signs 0) • a) = a := by
          cases signs 0 <;> simp [signedCoefficient]
        rw [ha]
        simp [a]
      · rw [Category.assoc, sndF]
        apply Pi.hom_ext
        intro i
        rw [Category.assoc, eqTail, qtail, Category.assoc]
  exact asIso f

omit [HasFiniteLimits C] in
@[reassoc]
theorem signedSumDifferenceIsoProduct_hom_fst {n : ℕ} (signs : Fin (n+1) → Bool)
    (target : 𝟙_ C ⟶ G) :
    (signedSumDifferenceIsoProduct G signs target).hom ≫ prod.fst =
      signedSumDifference G signs target := by
  simp [signedSumDifferenceIsoProduct]

end SignedFibreRows

section SignedFibreSchemes

open AlgebraicGeometry

/-- The same pullback square on the underlying schemes over a given base. -/
theorem signedSumFibre_isPullback_origin_scheme {S : Scheme.{u}} (E : Over S)
    [GrpObj E] [IsCommMonObj E] {n : ℕ} (signs : Fin n → Bool)
    (target : 𝟙_ (Over S) ⟶ E) :
    IsPullback (signedSumFibreι E signs target).left
      (CartesianMonoidalCategory.toUnit (signedSumFibre E signs target)).left
      (signedSumDifference E signs target).left (1 : (𝟙_ (Over S)) ⟶ E).left :=
  (signedSumFibre_isPullback_origin E signs target).map (Over.forget S)

theorem signedSumFibre_isClosedImmersion_of_closed_origin {S : Scheme.{u}} (E : Over S)
    [GrpObj E] [IsCommMonObj E] [IsClosedImmersion (1 : (𝟙_ (Over S)) ⟶ E).left]
    {n : ℕ} (signs : Fin n → Bool) (target : 𝟙_ (Over S) ⟶ E) :
    IsClosedImmersion (signedSumFibreι E signs target).left := by
  let square := signedSumFibre_isPullback_origin_scheme E signs target
  rw [← square.isoPullback_hom_fst]
  infer_instance

/-- The signed fibre's ideal is the inverse image of the origin ideal, with its scheme
structure preserved. -/
theorem signedSumFibre_ker_eq_origin_comap {S : Scheme.{u}} (E : Over S)
    [GrpObj E] [IsCommMonObj E] [IsClosedImmersion (1 : (𝟙_ (Over S)) ⟶ E).left]
    {n : ℕ} (signs : Fin n → Bool) (target : 𝟙_ (Over S) ⟶ E) :
    (1 : (𝟙_ (Over S)) ⟶ E).left.ker.comap (signedSumDifference E signs target).left =
      (signedSumFibreι E signs target).left.ker := by
  let square := signedSumFibre_isPullback_origin_scheme E signs target
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso square.isoPullback.hom, square.isoPullback_hom_fst]

/-- Inversion preserves the origin as a closed subscheme. -/
theorem origin_ker_comap_inv {S : Scheme.{u}} (E : Over S) [GrpObj E]
    [IsClosedImmersion (1 : (𝟙_ (Over S)) ⟶ E).left] :
    (1 : (𝟙_ (Over S)) ⟶ E).left.ker.comap (ι : E ⟶ E).left =
      (1 : (𝟙_ (Over S)) ⟶ E).left.ker := by
  let origin : 𝟙_ (Over S) ⟶ E := 1
  have commute : origin ≫ (ι : E ⟶ E) = 𝟙 _ ≫ origin := by
    rw [Category.id_comp]
    change (1 : 𝟙_ (Over S) ⟶ E) ≫ ι = 1
    simp only [← MonObj.one_eq_one, GrpObj.one_inv]
  have square : IsPullback origin (𝟙 _) (ι : E ⟶ E) origin :=
    IsPullback.of_vert_isIso ⟨commute⟩
  have rectangle : IsPullback origin.left (𝟙 _) (ι : E ⟶ E).left origin.left :=
    square.map (Over.forget S)
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso rectangle.isoPullback.hom, rectangle.isoPullback_hom_fst]

/-- The target-subtracted sum is flat when the group scheme is flat over its base. -/
theorem signedSumDifference_flat {S : Scheme.{u}} (E : Over S)
    [GrpObj E] [IsCommMonObj E] [Flat E.hom] {n : ℕ} (signs : Fin (n+1) → Bool)
    (target : 𝟙_ (Over S) ⟶ E) : Flat (signedSumDifference E signs target).left := by
  let i := signedSumDifferenceIsoProduct E signs target
  let _ : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget S).map i.hom))
  let _ : Flat (power E n).hom := power_property E @Flat ‹_› n
  let _ : Flat (prod.fst (X := E) (Y := power E n)).left := by
    rw [← Over.prodLeftIsoPullback_hom_fst]
    infer_instance
  rw [← signedSumDifferenceIsoProduct_hom_fst, Over.comp_left]
  change Flat (i.hom.left ≫ (prod.fst (X := E) (Y := power E n)).left)
  infer_instance

end SignedFibreSchemes

/-- A finite group killed by a prime-to-characteristic integer has cardinality
invertible in the field. This gives an invertible trace rank if the scalar map
is finite étale and its rank is read from the geometric kernel. -/
theorem card_ne_zero_of_zsmul_kills {K A : Type*} [Field K] [AddGroup A]
    [Finite A] {p : ℕ} [Fact p.Prime] [CharP K p] (d : ℤ) (hd : (d : K) ≠ 0)
    (kills : ∀ a : A, d • a = 0) : (Nat.card A : K) ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' (G := A) p
    ((CharP.cast_eq_zero_iff K p (Nat.card A)).mp h)
  have divides : addOrderOf a ∣ d.natAbs :=
    addOrderOf_dvd_of_nsmul_eq_zero (natAbs_nsmul_eq_zero.mpr (kills a))
  rw [ha] at divides
  exact hd ((CharP.intCast_eq_zero_iff K p d).mpr
    (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr divides)))

end SemaevGeometry.SchemeFibre

#print axioms SemaevGeometry.SchemeFibre.matrixMorphism_comp
#print axioms SemaevGeometry.SchemeFibre.matrixMorphism_scalar_π
#print axioms SemaevGeometry.SchemeFibre.matrixMorphism_scalar
#print axioms SemaevGeometry.SchemeFibre.matrixMorphism_adjugate
#print axioms SemaevGeometry.SchemeFibre.normalizedSignedFibre_head_affine
#print axioms SemaevGeometry.SchemeFibre.normalizedSignedFibre_tail_affine
#print axioms SemaevGeometry.SchemeFibre.normalizedSignedFibre_prior_affine
#print axioms SemaevGeometry.SchemeFibre.signedSumFibre_isPullback_origin
#print axioms SemaevGeometry.SchemeFibre.signedSumDifferenceIsoProduct
#print axioms SemaevGeometry.SchemeFibre.signedSumFibre_isPullback_origin_scheme
#print axioms SemaevGeometry.SchemeFibre.signedSumFibre_isClosedImmersion_of_closed_origin
#print axioms SemaevGeometry.SchemeFibre.signedSumFibre_ker_eq_origin_comap
#print axioms SemaevGeometry.SchemeFibre.origin_ker_comap_inv
#print axioms SemaevGeometry.SchemeFibre.signedSumDifference_flat
#print axioms SemaevGeometry.SchemeFibre.card_ne_zero_of_zsmul_kills
