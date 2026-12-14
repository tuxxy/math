module

public import StacksFrontier.Algebra.Homology.RightDerivedDelta
public import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.Normalized
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Decomposition
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SumSequence
public import StacksFrontier.AlgebraicGeometry.ProjectionFormulaInvertible.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorRightUnit

/-!
# Vanishing through an effective Cartier filtration

The sum sequence of Tag 0C4T is tensored with an invertible coefficient sheaf.
Affine cohomology comparison identifies the pushed-forward terms with
cohomology on their respective closed subschemes.
-/

public section

namespace SemaevGeometry.StacksCartierFiltration

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.RingedSpace Stacks.Divisors

universe u

/-- The tensor functor that twists the Cartier sequence on the ambient
scheme or one of its closed subschemes. -/
@[expose] noncomputable def tensorRight (X : Scheme.{u}) (L : X.Modules) : X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).flip.obj L

private noncomputable instance tensorRight_equivalence {X : Scheme.{u}} {L : X.Modules}
    [Stacks.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
      (structureRingSheaf X.toRingedSpace).property L] :
    (tensorRight X L).IsEquivalence :=
  Stacks.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor
    X.toRingedSpace.sheaf.obj (structureRingSheaf X.toRingedSpace).property L

private instance tensorRight_additive {X : Scheme.{u}} {L : X.Modules}
    [Stacks.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
      (structureRingSheaf X.toRingedSpace).property L] : (tensorRight X L).Additive :=
  (tensorRight X L).additive_of_preserves_binary_products

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring a short exact sequence by an invertible sheaf and applying
actual scheme cohomology propagates vanishing to the middle term. -/
theorem isZero_Hgroup_tensored_shortExact {X : Scheme.{u}} (L : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
      (structureRingSheaf X.toRingedSpace).property L]
    (q : ℕ) {S : ShortComplex X.Modules} (hs : S.ShortExact)
    (left : IsZero (Hgroup X.ringCatSheaf ⊤ q ((tensorRight X L).obj S.X₁)))
    (right : IsZero (Hgroup X.ringCatSheaf ⊤ q ((tensorRight X L).obj S.X₃))) :
    IsZero (Hgroup X.ringCatSheaf ⊤ q ((tensorRight X L).obj S.X₂)) := by
  have hsex : (S.map (tensorRight X L)).ShortExact :=
    ShortComplex.ShortExact.map_of_exact hs (tensorRight X L)
  let Q : X.Modules ⥤ AddCommGrpCat.{u} := secF X.ringCatSheaf ⊤
  have : Q.Additive := secFAdditive X.ringCatSheaf ⊤
  exact Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_X₂ hsex Q q left right

/-- The coefficient on an individual component when attached to `D` is the
ambient coefficient restricted to that component and tensored with the
restricted ideal sheaf of `D`. -/
@[expose] noncomputable def componentCoefficient {X : Scheme.{u}} (D C : X.IdealSheafData)
    (L : X.Modules) : C.subscheme.Modules :=
  (tensorRight C.subscheme ((Scheme.Modules.pullback C.subschemeι).obj L)).obj
    ((Scheme.Modules.pullback C.subschemeι).obj (negativeTwist D))

private noncomputable def cohomologyPushforwardIso {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsAffineHom f] (F : Y.Modules) [F.IsQuasicoherent] (q : ℕ) :
    Hgroup Y.ringCatSheaf ⊤ q F ≅ Hgroup X.ringCatSheaf ⊤ q ((Scheme.Modules.pushforward f).obj F) :=
  (Stacks.AffineCohomologyResolution.cohomologyPushforwardIso f q).app ⟨F, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
private noncomputable def projectionClosedIso {X : Scheme.{u}} (D : X.IdealSheafData)
    (L : X.Modules) [Stacks.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
      (structureRingSheaf X.toRingedSpace).property L] :
    (tensorRight X L).obj (Scheme.IdealSheafData.closedSubschemeStructureSheaf D) ≅
      (Scheme.Modules.pushforward D.subschemeι).obj ((Scheme.Modules.pullback D.subschemeι).obj L) :=
  (Stacks.ProjectionFormula.projectionFormulaIso D.subschemeι.toLRSHom.toShHom
    (SheafOfModules.unit D.subscheme.ringCatSheaf) L) ≪≫
    (Scheme.Modules.pushforward D.subschemeι).mapIso
      (Stacks.unitSheafTensorIso (O := ⟨D.subscheme.presheaf, D.subscheme.IsSheaf⟩)
        ((Scheme.Modules.pullback D.subschemeι).obj L))

set_option backward.isDefEq.respectTransparency false in
/-- A single effective Cartier sum step propagates the vanishing of the
actual sheaf cohomology of the previous divisor and the twisted new component. -/
theorem isZero_Hgroup_of_cartier_sum {X : Scheme.{u}} (D D' C : X.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) (hsum : D' = D * C)
    (L : X.Modules) [Stacks.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
      (structureRingSheaf X.toRingedSpace).property L] (q : ℕ)
    [((Scheme.Modules.pullback D.subschemeι).obj L).IsQuasicoherent]
    [((Scheme.Modules.pullback D'.subschemeι).obj L).IsQuasicoherent]
    [(componentCoefficient D C L).IsQuasicoherent]
    (prev : IsZero (Hgroup D.subscheme.ringCatSheaf ⊤ q
      ((Scheme.Modules.pullback D.subschemeι).obj L)))
    (layer : IsZero (Hgroup C.subscheme.ringCatSheaf ⊤ q (componentCoefficient D C L))) :
    IsZero (Hgroup D'.subscheme.ringCatSheaf ⊤ q ((Scheme.Modules.pullback D'.subschemeι).obj L)) := by
  have hmul : D * C ≤ D := by
    rw [Scheme.IdealSheafData.le_def]
    intro U
    change D.ideal U * C.ideal U ≤ D.ideal U
    exact Ideal.mul_le_left
  have hsub : D' ≤ D := hsum ▸ hmul
  obtain ⟨f, hz, hs⟩ := addEffectiveCartierDivisor_shortExact D D' C hD hsub hsum
  let S : ShortComplex X.Modules :=
    ShortComplex.mk f (Scheme.IdealSheafData.closedSubschemeRestriction hsub) hz
  let T := tensorRight X L
  let Q := Hfunctor X.ringCatSheaf ⊤ q
  let e₁ : T.obj S.X₁ ≅ (Scheme.Modules.pushforward C.subschemeι).obj
      (componentCoefficient D C L) :=
    Stacks.ProjectionFormula.projectionFormulaIso C.subschemeι.toLRSHom.toShHom
      ((Scheme.Modules.pullback C.subschemeι).obj (negativeTwist D)) L
  have h₁ : IsZero (Q.obj (T.obj S.X₁)) :=
    layer.of_iso (Q.mapIso e₁ ≪≫ (cohomologyPushforwardIso C.subschemeι _ q).symm)
  have h₃ : IsZero (Q.obj (T.obj S.X₃)) :=
    prev.of_iso (Q.mapIso (projectionClosedIso D L) ≪≫
      (cohomologyPushforwardIso D.subschemeι _ q).symm)
  have h₂ : IsZero (Q.obj (T.obj S.X₂)) :=
    isZero_Hgroup_tensored_shortExact L q hs h₁ h₃
  exact h₂.of_iso (cohomologyPushforwardIso D'.subschemeι _ q ≪≫
    (Q.mapIso (projectionClosedIso D' L)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Iterate the actual effective Cartier sum sequence over a finite list
of components. The step hypotheses allow repeated components. -/
theorem isZero_Hgroup_of_cartier_filtration {X : Scheme.{u}}
    (L : X.Modules) [Stacks.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
      (structureRingSheaf X.toRingedSpace).property L]
    (stages components : ℕ → X.IdealSheafData) (N q : ℕ)
    (cartier : ∀ j < N, IsEffectiveCartierDivisor (stages j))
    (sum : ∀ j < N, stages (j+1) = stages j * components j)
    (stageQC : ∀ j ≤ N, ((Scheme.Modules.pullback (stages j).subschemeι).obj L).IsQuasicoherent)
    (layerQC : ∀ j < N, (componentCoefficient (stages j) (components j) L).IsQuasicoherent)
    (start : IsZero (Hgroup (stages 0).subscheme.ringCatSheaf ⊤ q
      ((Scheme.Modules.pullback (stages 0).subschemeι).obj L)))
    (layers : ∀ j < N, IsZero (Hgroup (components j).subscheme.ringCatSheaf ⊤ q
      (componentCoefficient (stages j) (components j) L))) :
    IsZero (Hgroup (stages N).subscheme.ringCatSheaf ⊤ q
      ((Scheme.Modules.pullback (stages N).subschemeι).obj L)) := by
  suffices vanishes : ∀ j ≤ N, IsZero (Hgroup (stages j).subscheme.ringCatSheaf ⊤ q
    ((Scheme.Modules.pullback (stages j).subschemeι).obj L)) from vanishes N le_rfl
  intro j hj
  induction j with
  | zero => exact start
  | succ j ih =>
    have hj' : j < N := hj
    have _ := stageQC j hj'.le
    have _ := stageQC (j+1) hj
    have _ := layerQC j hj'
    exact isZero_Hgroup_of_cartier_sum (stages j) (stages (j+1)) (components j)
      (cartier j hj') (sum j hj') L q (ih hj'.le) (layers j hj')

/-- The product of a finitely supported list of component multiplicities. -/
abbrev componentProduct {X : Scheme.{u}} {I : Type*} (components : I → X.IdealSheafData)
    (a : I →₀ ℕ) : X.IdealSheafData :=
  a.prod fun i n => components i ^ n

set_option backward.isDefEq.respectTransparency false in
/-- A support cover by integral effective Cartier components suffices for the
vanishing induction. The multiplicities and their finite support come from
the actual decomposition theorem for effective Cartier divisors. -/
theorem isZero_Hgroup_of_cartier_support_cover {X : Scheme.{u}} [IsNoetherian X]
    (D : X.IdealSheafData) (hD : IsEffectiveCartierDivisor D)
    {I : Type*} (components : I → X.IdealSheafData)
    (cartier : ∀ i, IsIntegral (components i).subscheme ∧ IsEffectiveCartierDivisor (components i))
    (cover : ∀ x ∈ D.supportSet, ∃ i, x ∈ (components i).supportSet)
    (L : X.Modules) [Stacks.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
      (structureRingSheaf X.toRingedSpace).property L] (q : ℕ)
    (stageQC : ∀ a, ((Scheme.Modules.pullback (componentProduct components a).subschemeι).obj L).IsQuasicoherent)
    (layerQC : ∀ a i, (componentCoefficient (componentProduct components a) (components i) L).IsQuasicoherent)
    (start : IsZero (Hgroup (componentProduct components 0).subscheme.ringCatSheaf ⊤ q
      ((Scheme.Modules.pullback (componentProduct components 0).subschemeι).obj L)))
    (layers : ∀ a i, IsZero (Hgroup (components i).subscheme.ringCatSheaf ⊤ q
      (componentCoefficient (componentProduct components a) (components i) L))) :
    IsZero (Hgroup D.subscheme.ringCatSheaf ⊤ q ((Scheme.Modules.pullback D.subschemeι).obj L)) := by
  classical
  let P := componentProduct components
  let vanishes (a : I →₀ ℕ) :=
    IsZero (Hgroup (P a).subscheme.ringCatSheaf ⊤ q ((Scheme.Modules.pullback (P a).subschemeι).obj L))
  have addP (a b : I →₀ ℕ) : P (a + b) = P a * P b :=
    Finsupp.prod_add_index' (fun i => pow_zero (components i)) (fun i => pow_add (components i))
  have singleP (i : I) (n : ℕ) : P (Finsupp.single i n) = components i ^ n :=
    Finsupp.prod_single_index (pow_zero (components i))
  have oneMore (a : I →₀ ℕ) (i : I) (n : ℕ) :
      P (a + Finsupp.single i (n+1)) = P (a + Finsupp.single i n) * components i := by
    rw [addP, singleP, pow_succ, ← mul_assoc, ← singleP, ← addP]
  have all (a : I →₀ ℕ) : IsEffectiveCartierDivisor (P a) ∧ vanishes a := by
    induction a using Finsupp.induction with
    | zero =>
      exact ⟨by simpa [P, componentProduct] using (isEffectiveCartierDivisor_top (X := X)), start⟩
    | single_add i n a _ _ ih =>
      have repeated (k : ℕ) : IsEffectiveCartierDivisor (P (a + Finsupp.single i k)) ∧
          vanishes (a + Finsupp.single i k) := by
        induction k with
        | zero => simpa using ih
        | succ k hk =>
          have he := oneMore a i k
          have _ := stageQC (a + Finsupp.single i k)
          have _ := stageQC (a + Finsupp.single i (k+1))
          have _ := layerQC (a + Finsupp.single i k) i
          exact ⟨he ▸ isEffectiveCartierDivisor_mul _ _ hk.1 (cartier i).2,
            isZero_Hgroup_of_cartier_sum _ _ _ hk.1 he L q hk.2 (layers _ i)⟩
      simpa only [add_comm] using repeated n
  obtain ⟨a, ha⟩ := exists_finsupp_eq_prod_of_support_cover D hD components cartier cover
  rw [ha]
  exact (all a).2

end SemaevGeometry.StacksCartierFiltration

#print axioms SemaevGeometry.StacksCartierFiltration.isZero_Hgroup_tensored_shortExact
#print axioms SemaevGeometry.StacksCartierFiltration.isZero_Hgroup_of_cartier_sum
#print axioms SemaevGeometry.StacksCartierFiltration.isZero_Hgroup_of_cartier_filtration
#print axioms SemaevGeometry.StacksCartierFiltration.isZero_Hgroup_of_cartier_support_cover
