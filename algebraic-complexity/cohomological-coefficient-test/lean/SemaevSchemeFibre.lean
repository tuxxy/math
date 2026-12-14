module

public import SemaevGeometry
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Tactic.Abel

/-!
# An internal commutative group's signed-sum divisor

The normalized sum divisor is constructed as an equalizer. The
exterior-difference projection and its fibre decomposition are identified at
the level of the representing objects, over any category with the indicated
limits. This applies to commutative group schemes in the category of schemes
over a field.
-/

public section

namespace SemaevGeometry.SchemeFibre

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators CategoryTheory.MonObj MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [HasFiniteLimits C]

private noncomputable def binaryPoints (T A B : C) :
    (T ⟶ A ⨯ B) ≃ ((T ⟶ A) × (T ⟶ B)) where
  toFun f := (f ≫ prod.fst, f ≫ prod.snd)
  invFun x := prod.lift x.1 x.2
  left_inv f := by ext <;> simp
  right_inv x := by ext <;> simp

variable (G : C) [GrpObj G] [IsCommMonObj G]

/-- The finite power of the internal group object. -/
noncomputable abbrev power (n : ℕ) : C := ∏ᶜ fun _ : Fin n => G

noncomputable def powerZeroIso : power G 0 ≅ 𝟙_ C where
  hom := CartesianMonoidalCategory.toUnit _
  inv := Pi.lift fun i => Fin.elim0 i
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    exact Fin.elim0 i
  inv_hom_id := CartesianMonoidalCategory.toUnit_unique _ _

noncomputable def powerSuccIso (n : ℕ) : power G (n+1) ≅ G ⨯ power G n where
  hom := prod.lift (Pi.π (fun _ : Fin (n+1) => G) 0)
    (Pi.lift fun i => Pi.π (fun _ : Fin (n+1) => G) i.succ)
  inv := Pi.lift fun i => Fin.cases prod.fst
    (fun j => prod.snd ≫ Pi.π (fun _ : Fin n => G) j) i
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

omit [BraidedCategory C] [HasFiniteLimits C] [GrpObj G] [IsCommMonObj G] in
@[reassoc]
theorem powerSuccIso_hom_fst (n : ℕ) :
    (powerSuccIso G n).hom ≫ prod.fst = Pi.π (fun _ : Fin (n+1) => G) 0 := by
  simp [powerSuccIso]

omit [BraidedCategory C] [HasFiniteLimits C] [GrpObj G] [IsCommMonObj G] in
@[reassoc]
theorem powerSuccIso_hom_snd_π (n : ℕ) (i : Fin n) :
    (powerSuccIso G n).hom ≫ prod.snd ≫ Pi.π (fun _ : Fin n => G) i =
      Pi.π (fun _ : Fin (n+1) => G) i.succ := by
  simp [powerSuccIso]

private noncomputable def powerPoints (T : C) (n : ℕ) :
    (T ⟶ power G n) ≃ (Fin n → Additive (T ⟶ G)) where
  toFun f := fun i => Additive.ofMul (f ≫ Pi.π (fun _ : Fin n => G) i)
  invFun p := Pi.lift (fun i => Additive.toMul (p i))
  left_inv f := by
    apply Pi.hom_ext
    intro i
    simp
  right_inv p := by
    funext i
    simp

/-- The ambient product, with the last exterior coordinate distinguished. -/
noncomputable abbrev configuration (k m : ℕ) : C := power G (k+1) ⨯ (G ⨯ power G m)

private noncomputable def configurationPoints (T : C) (k m : ℕ) :
    (T ⟶ configuration G k m) ≃
      ((Fin (k+1) → Additive (T ⟶ G)) × Additive (T ⟶ G) ×
        (Fin m → Additive (T ⟶ G))) :=
  (binaryPoints T _ _).trans (Equiv.prodCongr (powerPoints G T (k+1))
    ((binaryPoints T _ _).trans (Equiv.prodCongr Additive.ofMul (powerPoints G T m))))

private def restrictPoint {T U : C} (f : T ⟶ U) :
    Additive (U ⟶ G) →+ Additive (T ⟶ G) :=
  ((yonedaGrpObj G).map f.op).hom.toAdditive

omit [BraidedCategory C] [HasFiniteLimits C] [IsCommMonObj G] in
private theorem restrictPoint_apply {T U : C} (f : T ⟶ U) (g : Additive (U ⟶ G)) :
    restrictPoint G f g = Additive.ofMul (f ≫ g.toMul) := rfl

/-- The sum morphism defining the normalized divisor. -/
noncomputable def sumMorphism (k m : ℕ) : configuration G k m ⟶ G :=
  let z := configurationPoints G (configuration G k m) k m (𝟙 _)
  Additive.toMul ((∑ i, z.1 i) + (z.2.1 + ∑ j, z.2.2 j))

omit [HasFiniteLimits C] in
private theorem sumMorphism_coordinates {T : C} {k m : ℕ}
    (f : T ⟶ configuration G k m) :
    let z := configurationPoints G T k m f
    Additive.ofMul (f ≫ sumMorphism G k m) = (∑ i, z.1 i) + (z.2.1 + ∑ j, z.2.2 j) := by
  dsimp only [sumMorphism]
  rw [← restrictPoint_apply G]
  simp only [map_add, map_sum, restrictPoint_apply]
  simp [configurationPoints, binaryPoints, powerPoints, Category.assoc]

/-- The group-scheme zero-sum divisor is the scheme-theoretic equalizer, so
its points over a test scheme obey the whole equation including nilpotents. -/
noncomputable abbrev sumDivisor (k m : ℕ) : C :=
  equalizer (sumMorphism G k m) (1 : configuration G k m ⟶ G)

/-- Inclusion of the normalized sum divisor in the ambient product. -/
noncomputable def sumDivisorι (k m : ℕ) : sumDivisor G k m ⟶ configuration G k m :=
  equalizer.ι (sumMorphism G k m) (1 : configuration G k m ⟶ G)

private noncomputable def divisorPoints (T : C) (k m : ℕ) :
    (T ⟶ sumDivisor G k m) ≃ FixedSumPoints (Additive (T ⟶ G)) k m 0 where
  toFun f := ⟨configurationPoints G T k m (f ≫ equalizer.ι _ _), by
    rw [← sumMorphism_coordinates G (f ≫ equalizer.ι _ _)]
    change (f ≫ equalizer.ι _ _) ≫ sumMorphism G k m = (1 : T ⟶ G)
    rw [Category.assoc, equalizer.condition]
    simp only [MonObj.comp_one]⟩
  invFun z := equalizer.lift ((configurationPoints G T k m).symm z.1) (by
    let f := (configurationPoints G T k m).symm z.1
    have hz : configurationPoints G T k m f = z.1 := Equiv.apply_symm_apply _ _
    apply Additive.ofMul.injective
    rw [show Additive.ofMul (f ≫ sumMorphism G k m) = 0 by
      rw [sumMorphism_coordinates G f, hz]
      exact z.2]
    rw [MonObj.comp_one]
    rfl)
  left_inv f := by
    apply equalizer.hom_ext
    simp
  right_inv z := by
    apply Subtype.ext
    simp

/-- The exterior-difference base times the free fibre coordinates. -/
noncomputable abbrev baseTimesFibre (k m : ℕ) : C := power G m ⨯ (power G k ⨯ G)

private noncomputable def baseTimesFibrePoints (T : C) (k m : ℕ) :
    (T ⟶ baseTimesFibre G k m) ≃
      ((Fin m → Additive (T ⟶ G)) × ((Fin k → Additive (T ⟶ G)) × Additive (T ⟶ G))) :=
  (binaryPoints T _ _).trans (Equiv.prodCongr (powerPoints G T m)
    ((binaryPoints T _ _).trans (Equiv.prodCongr (powerPoints G T k) Additive.ofMul)))

private def restrictFibreCoordinates {T U : C} {k m : ℕ} (f : T ⟶ U)
    (z : (Fin m → Additive (U ⟶ G)) × (Fin k → Additive (U ⟶ G)) × Additive (U ⟶ G)) :
    (Fin m → Additive (T ⟶ G)) × (Fin k → Additive (T ⟶ G)) × Additive (T ⟶ G) :=
  (fun j => restrictPoint G f (z.1 j), fun i => restrictPoint G f (z.2.1 i),
    restrictPoint G f z.2.2)

omit [BraidedCategory C] [HasFiniteLimits C] [IsCommMonObj G] in
private theorem baseTimesFibrePoints_comp {T U : C} {k m : ℕ} (f : T ⟶ U)
    (g : U ⟶ baseTimesFibre G k m) :
    baseTimesFibrePoints G T k m (f ≫ g) =
      restrictFibreCoordinates G f (baseTimesFibrePoints G U k m g) := by
  simp [baseTimesFibrePoints, binaryPoints, powerPoints, restrictFibreCoordinates,
    restrictPoint_apply, Category.assoc]

private theorem exteriorDifference_comp {T U : C} {k m : ℕ} (f : T ⟶ U)
    (g : U ⟶ sumDivisor G k m) :
    exteriorDifferenceEquiv (divisorPoints G T k m (f ≫ g)) =
      restrictFibreCoordinates G f (exteriorDifferenceEquiv (divisorPoints G U k m g)) := by
  let left := (divisorPoints G T k m (f ≫ g)).1
  let right := (divisorPoints G U k m g).1
  have hcoords : left = (fun i => restrictPoint G f (right.1 i),
      restrictPoint G f right.2.1, fun j => restrictPoint G f (right.2.2 j)) := by
    let inclusion : sumDivisor G k m ⟶ configuration G k m := equalizer.ι _ _
    let z := configurationPoints G U k m (g ≫ inclusion)
    change configurationPoints G T k m ((f ≫ g) ≫ inclusion) =
      (fun i => restrictPoint G f (z.1 i), restrictPoint G f z.2.1,
        fun j => restrictPoint G f (z.2.2 j))
    simp [z, configurationPoints, binaryPoints, powerPoints, restrictPoint_apply, Category.assoc]
  change ((fun j => left.2.2 j - left.2.1), (fun i : Fin k => left.1 i.succ, left.2.1)) =
    ((fun j => restrictPoint G f (right.2.2 j - right.2.1)),
      (fun i : Fin k => restrictPoint G f (right.1 i.succ), restrictPoint G f right.2.1))
  rw [hcoords]
  simp only [map_sub]

private noncomputable def divisorToProductPoints (T : C) (k m : ℕ) :
    (T ⟶ sumDivisor G k m) ≃ (T ⟶ baseTimesFibre G k m) :=
  ((divisorPoints G T k m).trans exteriorDifferenceEquiv).trans
    (baseTimesFibrePoints G T k m).symm

private theorem divisorToProductPoints_comp {T U : C} {k m : ℕ} (f : T ⟶ U)
    (g : U ⟶ sumDivisor G k m) :
    divisorToProductPoints G T k m (f ≫ g) = f ≫ divisorToProductPoints G U k m g := by
  apply (baseTimesFibrePoints G T k m).injective
  rw [baseTimesFibrePoints_comp]
  simpa only [divisorToProductPoints, Equiv.trans_apply, Equiv.apply_symm_apply] using
    exteriorDifference_comp G f g

/-- The actual product isomorphism of the representing objects. For a group
scheme over a field, this is an isomorphism of schemes over that field. -/
noncomputable def sumDivisorIsoProduct (k m : ℕ) :
    sumDivisor G k m ≅ baseTimesFibre G k m where
  hom := divisorToProductPoints G _ k m (𝟙 _)
  inv := (divisorToProductPoints G _ k m).symm (𝟙 _)
  hom_inv_id := by
    apply (divisorToProductPoints G (sumDivisor G k m) k m).injective
    rw [divisorToProductPoints_comp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    have h := divisorToProductPoints_comp G
      ((divisorToProductPoints G (baseTimesFibre G k m) k m).symm (𝟙 _))
      (𝟙 (sumDivisor G k m))
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using h.symm

/-- The morphism sending every non-distinguished exterior coordinate to its
difference with the distinguished one. -/
noncomputable def exteriorDifferenceProjection (k m : ℕ) :
    sumDivisor G k m ⟶ power G m := (sumDivisorIsoProduct G k m).hom ≫ prod.fst

private theorem sumDivisorIsoProduct_hom_comp {T : C} {k m : ℕ} (x : T ⟶ sumDivisor G k m) :
    x ≫ (sumDivisorIsoProduct G k m).hom = divisorToProductPoints G T k m x := by
  have h := divisorToProductPoints_comp G x (𝟙 (sumDivisor G k m))
  simpa only [Category.comp_id, sumDivisorIsoProduct] using h.symm

private theorem exteriorDifferenceProjection_coordinates {T : C} {k m : ℕ}
    (x : T ⟶ sumDivisor G k m) :
    powerPoints G T m (x ≫ exteriorDifferenceProjection G k m) =
      exteriorDifference (divisorPoints G T k m x) := by
  have h := congrArg (fun y => (baseTimesFibrePoints G T k m y).1)
    (sumDivisorIsoProduct_hom_comp G x)
  change _ = (baseTimesFibrePoints G T k m (divisorToProductPoints G T k m x)).1 at h
  rw [show baseTimesFibrePoints G T k m (divisorToProductPoints G T k m x) =
    exteriorDifferenceEquiv (divisorPoints G T k m x) from Equiv.apply_symm_apply _ _] at h
  change powerPoints G T m ((x ≫ (sumDivisorIsoProduct G k m).hom) ≫ prod.fst) = _ at h
  rw [Category.assoc] at h
  exact h

section OverScheme

open AlgebraicGeometry

variable {S : Scheme.{u}} (E : Over S) [GrpObj E] [IsCommMonObj E]

/-- The scheme-theoretic sum divisor is closed when the group scheme is
separated over the base. -/
theorem sumDivisor_isClosedImmersion [IsSeparated E.hom] (k m : ℕ) :
    IsClosedImmersion (sumDivisorι E k m).left := by
  unfold sumDivisorι
  infer_instance

/-- Forgetting the structure morphism gives an isomorphism of the actual
schemes underlying the divisor and the product. -/
noncomputable def sumDivisorSchemeIsoProduct (k m : ℕ) :
    (sumDivisor E k m).left ≅ (baseTimesFibre E k m).left :=
  (Over.forget S).mapIso (sumDivisorIsoProduct E k m)

variable (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative] [P.IsStableUnderBaseChange]

omit [P.IsMultiplicative] in
private theorem productProjection_property (A B : Over S) (hB : P B.hom) :
    P (prod.fst (X := A) (Y := B)).left := by
  rw [← Over.prodLeftIsoPullback_hom_fst, P.cancel_left_of_respectsIso]
  exact P.pullback_fst _ _ hB

private theorem product_property (A B : Over S) (hA : P A.hom) (hB : P B.hom) :
    P (A ⨯ B).hom := by
  rw [← Over.w (prod.fst (X := A) (Y := B))]
  exact P.comp_mem _ _ (productProjection_property P A B hB) hA

omit [GrpObj E] [IsCommMonObj E] in
theorem power_property (hE : P E.hom) (n : ℕ) : P (power E n).hom := by
  induction n with
  | zero =>
    let e := powerZeroIso E
    let _ : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
    rw [← Over.w e.hom, P.cancel_left_of_respectsIso]
    exact P.of_isIso (𝟙 S)
  | succ n ih =>
    let e := powerSuccIso E n
    let _ : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
    rw [← Over.w e.hom, P.cancel_left_of_respectsIso]
    exact product_property P E (power E n) hE ih

/-- Any multiplicative, base-change-stable property of the structural group
morphism holds for the exterior-difference projection. Its fibres are
products of copies of the original group. -/
theorem exteriorDifferenceProjection_property (hE : P E.hom) (k m : ℕ) :
    P (exteriorDifferenceProjection E k m).left := by
  let e := sumDivisorIsoProduct E k m
  let _ : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  change P ((e.hom ≫ prod.fst).left)
  rw [Over.comp_left, P.cancel_left_of_respectsIso]
  exact productProjection_property P (power E m) (power E k ⨯ E)
    (product_property P (power E k) E (power_property E P hE k) hE)

/-- The projection needed for coherent base change is flat. -/
theorem exteriorDifferenceProjection_flat [Flat E.hom] (k m : ℕ) :
    Flat (exteriorDifferenceProjection E k m).left :=
  exteriorDifferenceProjection_property E @Flat ‹_› k m

/-- The projection needed for coherent base change is proper. -/
theorem exteriorDifferenceProjection_proper [IsProper E.hom] (k m : ℕ) :
    IsProper (exteriorDifferenceProjection E k m).left :=
  exteriorDifferenceProjection_property E @IsProper ‹_› k m

end OverScheme

end SemaevGeometry.SchemeFibre

@[expose] public section

namespace SemaevGeometry.SchemeFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators CategoryTheory.MonObj MonoidalCategory

universe u v

section Internal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [HasFiniteLimits C] (G : C) [GrpObj G] [IsCommMonObj G]

/-- The actual signed sum morphism on the finite power of a group object. -/
noncomputable def signedSumMorphism {n : ℕ} (signs : Fin n → Bool) : power G n ⟶ G :=
  Additive.toMul (∑ i, if signs i then -Additive.ofMul (Pi.π (fun _ : Fin n => G) i)
    else Additive.ofMul (Pi.π (fun _ : Fin n => G) i))

omit [HasFiniteLimits C] in
theorem signedSumMorphism_comp {n : ℕ} (signs : Fin n → Bool) {T : C} (p : T ⟶ power G n) :
    Additive.ofMul (p ≫ signedSumMorphism G signs) =
      ∑ i, if signs i then -Additive.ofMul (p ≫ Pi.π (fun _ : Fin n => G) i)
        else Additive.ofMul (p ≫ Pi.π (fun _ : Fin n => G) i) := by
  let precomp : Additive (power G n ⟶ G) →+ Additive (T ⟶ G) :=
    ((yonedaGrpObj G).map p.op).hom.toAdditive
  change precomp (∑ i, if signs i then -Additive.ofMul (Pi.π (fun _ : Fin n => G) i)
    else Additive.ofMul (Pi.π (fun _ : Fin n => G) i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases signs i <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_neg] <;> rfl

/-- The scheme-theoretic fibre of the signed sum at a fixed point. -/
noncomputable abbrev signedSumFibre {n : ℕ} (signs : Fin n → Bool) (target : 𝟙_ C ⟶ G) : C :=
  equalizer (signedSumMorphism G signs) (CartesianMonoidalCategory.toUnit _ ≫ target)

/-- Its inclusion in the original power. -/
noncomputable abbrev signedSumFibreι {n : ℕ} (signs : Fin n → Bool) (target : 𝟙_ C ⟶ G) :
    signedSumFibre G signs target ⟶ power G n := equalizer.ι _ _

theorem factors_signedSumFibre_iff {n : ℕ} (signs : Fin n → Bool) (target : 𝟙_ C ⟶ G)
    {T : C} (p : T ⟶ power G n) :
    (∃ x : T ⟶ signedSumFibre G signs target, x ≫ signedSumFibreι G signs target = p) ↔
      (∑ i, if signs i then -Additive.ofMul (p ≫ Pi.π (fun _ : Fin n => G) i)
        else Additive.ofMul (p ≫ Pi.π (fun _ : Fin n => G) i)) =
        Additive.ofMul (CartesianMonoidalCategory.toUnit T ≫ target) := by
  rw [← signedSumMorphism_comp]
  constructor
  · rintro ⟨x, rfl⟩
    apply congrArg Additive.ofMul
    have eqUnit : (x ≫ signedSumFibreι G signs target) ≫
        CartesianMonoidalCategory.toUnit (power G n) =
        CartesianMonoidalCategory.toUnit T := CartesianMonoidalCategory.toUnit_unique _ _
    rw [Category.assoc, equalizer.condition]
    simpa only [Category.assoc] using congrArg (fun a : T ⟶ 𝟙_ C => a ≫ target) eqUnit
  · intro h
    have factors : p ≫ signedSumMorphism G signs = p ≫ (CartesianMonoidalCategory.toUnit _ ≫ target) := by
      have eqUnit : p ≫ CartesianMonoidalCategory.toUnit (power G n) =
          CartesianMonoidalCategory.toUnit T := CartesianMonoidalCategory.toUnit_unique _ _
      rw [← Category.assoc, eqUnit]
      exact Additive.ofMul.injective h
    exact ⟨equalizer.lift p factors, equalizer.lift_ι _ _⟩

/-- For a nonempty tuple, the tail coordinates freely parameterize the
scheme-theoretic signed fibre. The first coordinate is uniquely recovered
over every test object, including nonreduced ones. -/
noncomputable def signedSumFibreIsoTail {n : ℕ} (signs : Fin (n+1) → Bool)
    (target : 𝟙_ C ⟶ G) : signedSumFibre G signs target ≅ power G n := by
  let inclusion := signedSumFibreι G signs target
  let proj := Pi.π (fun _ : Fin (n+1) => G)
  let tail : signedSumFibre G signs target ⟶ power G n := Pi.lift fun i => inclusion ≫ proj i.succ
  have evalTail {T : C} (p : T ⟶ signedSumFibre G signs target) (i : Fin n) :
      (p ≫ tail) ≫ Pi.π (fun _ : Fin n => G) i = (p ≫ inclusion) ≫ proj i.succ := by
    simp [tail, Category.assoc]
  have headEquation {T : C} (p : T ⟶ signedSumFibre G signs target) :
      let x := Additive.ofMul ((p ≫ inclusion) ≫ proj (0 : Fin (n+1)))
      (if signs 0 then -x else x) +
        (∑ i : Fin n, if signs i.succ then -Additive.ofMul ((p ≫ tail) ≫ Pi.π _ i)
          else Additive.ofMul ((p ≫ tail) ≫ Pi.π _ i)) =
        Additive.ofMul (CartesianMonoidalCategory.toUnit T ≫ target) := by
    dsimp only
    have h := (factors_signedSumFibre_iff G signs target (p ≫ inclusion)).mp ⟨p, rfl⟩
    rw [Fin.sum_univ_succ] at h
    simpa only [evalTail] using h
  have iso : IsIso tail := by
    apply isIso_of_yoneda_map_bijective
    intro T
    change Function.Bijective (fun p : T ⟶ signedSumFibre G signs target => p ≫ tail)
    constructor
    · intro p q same
      change p ≫ tail = q ≫ tail at same
      apply equalizer.hom_ext
      apply Pi.hom_ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hp := headEquation p
        have hq := headEquation q
        dsimp only at hp hq
        rw [same, ← hq] at hp
        have head := add_right_cancel hp
        apply Additive.ofMul.injective
        cases h : signs 0 <;> simpa [h] using head
      · rw [← evalTail p j, ← evalTail q j, same]
    · intro p
      let other := ∑ i : Fin n, if signs i.succ then -Additive.ofMul (p ≫ Pi.π _ i)
        else Additive.ofMul (p ≫ Pi.π _ i)
      let value := Additive.ofMul (CartesianMonoidalCategory.toUnit T ≫ target) - other
      let first := Additive.toMul (if signs 0 then -value else value)
      let x : T ⟶ power G (n+1) := Pi.lift (Fin.cases first fun i => p ≫ Pi.π _ i)
      have head : x ≫ proj 0 = first := by simp [x, proj]
      have tailCoords (i : Fin n) : x ≫ proj i.succ = p ≫ Pi.π _ i := by simp [x, proj]
      have equation : (∑ i, if signs i then -Additive.ofMul (x ≫ proj i)
          else Additive.ofMul (x ≫ proj i)) =
          Additive.ofMul (CartesianMonoidalCategory.toUnit T ≫ target) := by
        rw [Fin.sum_univ_succ, head]
        simp only [tailCoords, first]
        change (if signs 0 then -(if signs 0 then -value else value)
          else if signs 0 then -value else value) + other = _
        cases h : signs 0 <;> simp_all [value]
      obtain ⟨q, hq⟩ := (factors_signedSumFibre_iff G signs target x).mpr equation
      refine ⟨q, Pi.hom_ext _ _ (fun i => ?_)⟩
      rw [evalTail, show q ≫ inclusion = x from hq, tailCoords]
  exact asIso tail

/-- The forward parametrization is projection onto the tail coordinates. -/
@[reassoc]
theorem signedSumFibreIsoTail_hom_π {n : ℕ} (signs : Fin (n+1) → Bool)
    (target : 𝟙_ C ⟶ G) (i : Fin n) :
    (signedSumFibreIsoTail G signs target).hom ≫ Pi.π (fun _ : Fin n => G) i =
      signedSumFibreι G signs target ≫ Pi.π (fun _ : Fin (n+1) => G) i.succ := by
  change (Pi.lift fun j : Fin n => signedSumFibreι G signs target ≫
    Pi.π (fun _ : Fin (n+1) => G) j.succ) ≫ _ = _
  simp

/-- The inverse parametrization agrees with the original coordinates on the tail. -/
@[reassoc]
theorem signedSumFibreIsoTail_inv_π_succ {n : ℕ} (signs : Fin (n+1) → Bool)
    (target : 𝟙_ C ⟶ G) (i : Fin n) :
    (signedSumFibreIsoTail G signs target).inv ≫ signedSumFibreι G signs target ≫
      Pi.π (fun _ : Fin (n+1) => G) i.succ = Pi.π (fun _ : Fin n => G) i := by
  rw [← signedSumFibreIsoTail_hom_π, Iso.inv_hom_id_assoc]

/-- The integer coefficient of a signed summand. -/
def signedCoefficient (negative : Bool) : ℤ := if negative then -1 else 1

theorem signedCoefficient_zsmul {M : Type*} [AddGroup M] (negative : Bool) (x : M) :
    signedCoefficient negative • x = if negative then -x else x := by
  cases negative <;> simp [signedCoefficient]

private theorem signedCoefficient_involutive {M : Type*} [AddGroup M] (negative : Bool) (x : M) :
    signedCoefficient negative • (signedCoefficient negative • x) = x := by
  cases negative <;> simp [signedCoefficient]

/-- Normalize the tail coordinates by applying inversion exactly where the current sum
has a negative coefficient. -/
noncomputable def signNormalization {n : ℕ} (signs : Fin n → Bool) : power G n ≅ power G n :=
  Pi.mapIso (fun i => if signs i then asIso (ι : G ⟶ G) else Iso.refl G)

omit [HasFiniteLimits C] [BraidedCategory C] [IsCommMonObj G] in
theorem signNormalization_π {n : ℕ} (signs : Fin n → Bool) (i : Fin n) :
    Additive.ofMul ((signNormalization G signs).hom ≫ Pi.π (fun _ : Fin n => G) i) =
      signedCoefficient (signs i) • Additive.ofMul (Pi.π (fun _ : Fin n => G) i) := by
  rw [signNormalization, Pi.mapIso_hom_π]
  cases signs i
  · simp [signedCoefficient]
  · simp only [ite_true, asIso_hom, signedCoefficient, neg_one_zsmul]
    change _ = Additive.ofMul ((Pi.π (fun _ : Fin n => G) i)⁻¹)
    rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]

/-- Parametrize the signed fibre with coordinates in which its tail sum has all coefficients one. -/
noncomputable def normalizedSignedFibreIso {n : ℕ} (signs : Fin (n+1) → Bool)
    (target : 𝟙_ C ⟶ G) : power G n ≅ signedSumFibre G signs target :=
  signNormalization G (fun i : Fin n => signs i.succ) ≪≫ (signedSumFibreIsoTail G signs target).symm

theorem normalizedSignedFibre_tail {n : ℕ} (signs : Fin (n+1) → Bool)
    (target : 𝟙_ C ⟶ G) (i : Fin n) :
    Additive.ofMul ((normalizedSignedFibreIso G signs target).hom ≫ signedSumFibreι G signs target ≫
      Pi.π (fun _ : Fin (n+1) => G) i.succ) =
      signedCoefficient (signs i.succ) • Additive.ofMul (Pi.π (fun _ : Fin n => G) i) := by
  simp only [normalizedSignedFibreIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    signedSumFibreIsoTail_inv_π_succ]
  exact signNormalization_π G (fun j : Fin n => signs j.succ) i

/-- The omitted coordinate is the signed difference between the target and the ordinary sum
of the normalized free coordinates. -/
theorem normalizedSignedFibre_head {n : ℕ} (signs : Fin (n+1) → Bool) (target : 𝟙_ C ⟶ G) :
    Additive.ofMul ((normalizedSignedFibreIso G signs target).hom ≫ signedSumFibreι G signs target ≫
      Pi.π (fun _ : Fin (n+1) => G) 0) =
      signedCoefficient (signs 0) •
        (Additive.ofMul (CartesianMonoidalCategory.toUnit (power G n) ≫ target) -
          ∑ i, Additive.ofMul (Pi.π (fun _ : Fin n => G) i)) := by
  let e := (normalizedSignedFibreIso G signs target).hom
  let f := e ≫ signedSumFibreι G signs target
  have eq := (factors_signedSumFibre_iff G signs target f).mp ⟨e, rfl⟩
  rw [Fin.sum_univ_succ] at eq
  simp_rw [← signedCoefficient_zsmul] at eq
  simp only [f, e, Category.assoc, normalizedSignedFibre_tail, signedCoefficient_involutive] at eq
  have heq := congrArg (signedCoefficient (signs 0) • ·) (eq_sub_of_add_eq eq)
  simpa only [signedCoefficient_involutive] using heq

/-- Restricting an earlier signed sum to the normalized fibre gives an affine row. -/
theorem normalizedSignedFibre_signedRow {n : ℕ} (signs previous : Fin (n+1) → Bool)
    (target : 𝟙_ C ⟶ G) :
    Additive.ofMul ((normalizedSignedFibreIso G signs target).hom ≫ signedSumFibreι G signs target ≫
      signedSumMorphism G previous) =
      (∑ i : Fin n, (signedCoefficient (previous i.succ) * signedCoefficient (signs i.succ) -
        signedCoefficient (previous 0) * signedCoefficient (signs 0)) •
          Additive.ofMul (Pi.π (fun _ : Fin n => G) i)) +
      (signedCoefficient (previous 0) * signedCoefficient (signs 0)) •
        Additive.ofMul (CartesianMonoidalCategory.toUnit (power G n) ≫ target) := by
  rw [← Category.assoc, signedSumMorphism_comp, Fin.sum_univ_succ]
  simp_rw [← signedCoefficient_zsmul, Category.assoc, normalizedSignedFibre_head,
    normalizedSignedFibre_tail, smul_smul, smul_sub, Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]
  abel

end Internal

end SemaevGeometry.SchemeFibre
