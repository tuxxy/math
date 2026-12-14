module

public import SemaevSignedDivisor
public import Mathlib.Algebra.MvPolynomial.Funext
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFieldPoint

/-! Support of the pulled-back zero scheme of the multihomogeneous section. -/

@[expose] public noncomputable section

namespace SemaevGeometry.SchemeFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SemaevLastFall
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Once evaluation of the section at rational points is expressed in homogeneous coordinates,
the support of its pulled-back zero scheme is exactly the union of the signed fibres. -/
theorem supportSet_zeroScheme_comap_eq_signedSumFibres {K : Type u} [Field K] [IsAlgClosed K]
    [DecidableEq K] {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n : ℕ}
    (E : Over (Spec (.of K))) [GrpObj E] [IsCommMonObj E] [IsSeparated E.hom]
    [LocallyOfFiniteType (power E (n+1)).hom]
    (points : Additive ((𝟙_ (Over (Spec (.of K)))) ⟶ E) ≃+ W.Point)
    (Q : (𝟙_ (Over (Spec (.of K)))) ⟶ E) (t : K)
    (target : pointAbscissa (points (Additive.ofMul Q)) = some t)
    {X : Scheme.{u}} (g : (power E (n+1)).left ⟶ X) (L : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤))
    (pairs : ((𝟙_ (Over (Spec (.of K)))) ⟶ power E (n+1)) → Fin (n+1) → K × K)
    (nonzero : ∀ P i, pairs P i ≠ (0,0))
    (abscissa : ∀ P i, normalizedSemaevAbscissa (pairs P i) =
      pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) i))))
    (evaluation : ∀ P, pullbackGlobalSections (P.left ≫ g) L s = 0 ↔
      MvPolynomial.eval (Sum.elim (fun i => (pairs P i).1) (fun i => (pairs P i).2))
        (multihomogenize (2^n) (recursiveSemaevAt n W t)) = 0) :
    ((zeroScheme X L s).comap g).supportSet =
      ⋃ signs : Fin (n+1) → Bool, (signedSumFibreι E signs Q).left.ker.supportSet := by
  apply supportSet_eq_signedSumFibres_of_multihomogenize E points Q t target _ pairs nonzero abscissa
  intro P
  rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support, Scheme.IdealSheafData.support_comap]
  let f := P.left ≫ g
  let I := zeroScheme X L s
  change f (IsLocalRing.closedPoint K) ∈ I.support ↔ _
  exact (I.exists_lift_subschemeι_iff_mem_support f).symm.trans
    ((pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X L s f).symm.trans (evaluation P))

set_option backward.isDefEq.respectTransparency false in
/-- The support criterion uses `(x,1)` for the finite abscissa and `(1,0)` at infinity. -/
theorem supportSet_zeroScheme_comap_eq_signedSumFibres_normalized {K : Type u} [Field K] [IsAlgClosed K]
    [DecidableEq K] {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n : ℕ}
    (E : Over (Spec (.of K))) [GrpObj E] [IsCommMonObj E] [IsSeparated E.hom]
    [LocallyOfFiniteType (power E (n+1)).hom]
    (points : Additive ((𝟙_ (Over (Spec (.of K)))) ⟶ E) ≃+ W.Point)
    (Q : (𝟙_ (Over (Spec (.of K)))) ⟶ E) (t : K)
    (target : pointAbscissa (points (Additive.ofMul Q)) = some t)
    {X : Scheme.{u}} (g : (power E (n+1)).left ⟶ X) (L : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤))
    (evaluation : ∀ P : (𝟙_ (Over (Spec (.of K)))) ⟶ power E (n+1),
      let pairs := fun i => semaevProjectivePair
        (pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) i))))
      pullbackGlobalSections (P.left ≫ g) L s = 0 ↔
        MvPolynomial.eval (Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2))
          (multihomogenize (2^n) (recursiveSemaevAt n W t)) = 0) :
    ((zeroScheme X L s).comap g).supportSet =
      ⋃ signs : Fin (n+1) → Bool, (signedSumFibreι E signs Q).left.ker.supportSet := by
  exact supportSet_zeroScheme_comap_eq_signedSumFibres E points Q t target g L s
    (fun P i => semaevProjectivePair
      (pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) i)))))
    (fun P i => by
      generalize pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) i))) = x
      cases x <;> simp [semaevProjectivePair])
    (fun P i => by
      generalize pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) i))) = x
      cases x <;> simp [semaevProjectivePair, normalizedSemaevAbscissa])
    evaluation

set_option backward.isDefEq.respectTransparency false in
/-- A leading face that is a positive power of a lower-arity source has
the same signed-sum support. The zero-scheme ideal retains its multiplicity. -/
theorem supportSet_zeroScheme_comap_eq_signedSumFibres_pow_normalized
    {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n : ℕ}
    (E : Over (Spec (.of K))) [GrpObj E] [IsCommMonObj E] [IsSeparated E.hom]
    [LocallyOfFiniteType (power E (n+1)).hom]
    (points : Additive ((𝟙_ (Over (Spec (.of K)))) ⟶ E) ≃+ W.Point)
    (Q : (𝟙_ (Over (Spec (.of K)))) ⟶ E) (t : K)
    (target : pointAbscissa (points (Additive.ofMul Q)) = some t)
    {X : Scheme.{u}} (g : (power E (n+1)).left ⟶ X) (L : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (exponent : ℕ) (positive : 0 < exponent)
    (evaluation : ∀ P : (𝟙_ (Over (Spec (.of K)))) ⟶ power E (n+1),
      let pairs := fun i => semaevProjectivePair
        (pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) i))))
      pullbackGlobalSections (P.left ≫ g) L s = 0 ↔
        MvPolynomial.eval (Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2))
          (multihomogenize (exponent * 2^n) ((recursiveSemaevAt n W t)^exponent)) = 0) :
    ((zeroScheme X L s).comap g).supportSet =
      ⋃ signs : Fin (n+1) → Bool, (signedSumFibreι E signs Q).left.ker.supportSet := by
  apply supportSet_zeroScheme_comap_eq_signedSumFibres_normalized E points Q t target g L s
  intro P
  exact (evaluation P).trans (eval_multihomogenize_recursiveSemaevAt_pow_zero_iff n exponent W t
    (fun i => pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin (n+1) => E) i)))) positive)

set_option backward.isDefEq.respectTransparency false in
/-- An ordinary nonzero polynomial value on the finite chart witnesses that
the projective section is nonzero. Every finite abscissa has a lift to the curve. -/
theorem section_ne_zero_of_normalized_projectiveEvaluation
    {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {n : ℕ}
    (E : Over (Spec (.of K))) [GrpObj E] [IsCommMonObj E]
    (points : Additive ((𝟙_ (Over (Spec (.of K)))) ⟶ E) ≃+ W.Point)
    {X : Scheme.{u}} (g : (power E n).left ⟶ X) (L : X.Modules) (s : Γ(L, ⊤))
    (p : MvPolynomial (Fin n) K) (d : ℕ) (nonzero : p ≠ 0)
    (evaluation : ∀ P : (𝟙_ (Over (Spec (.of K)))) ⟶ power E n,
      let pairs := fun i => semaevProjectivePair
        (pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin n => E) i))))
      pullbackGlobalSections (P.left ≫ g) L s = 0 ↔
        MvPolynomial.eval (Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2))
          (multihomogenize d p) = 0) :
    s ≠ 0 := by
  classical
  have hex : ∃ x : Fin n → K, MvPolynomial.eval x p ≠ 0 := by
    by_contra! h
    exact nonzero (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  obtain ⟨x, hx⟩ := hex
  choose y hy using fun i => pointAbscissaSurjective (W := W) (some (x i))
  let yOver (i : Fin n) : (𝟙_ (Over (Spec (.of K)))) ⟶ E := Additive.toMul (points.symm (y i))
  let P : (𝟙_ (Over (Spec (.of K)))) ⟶ power E n := Pi.lift yOver
  let z (i : Fin n) :=
    semaevProjectivePair (pointAbscissa (points (Additive.ofMul (P ≫ Pi.π (fun _ : Fin n => E) i))))
  have hz : z = fun i => (x i, 1) := by
    funext i
    change semaevProjectivePair (pointAbscissa (points (Additive.ofMul
      (Pi.lift yOver ≫ Pi.π (fun _ : Fin n => E) i)))) = _
    rw [Pi.lift_comp_π]
    change semaevProjectivePair (pointAbscissa (points (points.symm (y i)))) = _
    simp only [AddEquiv.apply_symm_apply, hy i, semaevProjectivePair]
  intro hs
  have hpull : pullbackGlobalSections (P.left ≫ g) L s = 0 := by
    rw [hs, map_zero]
  have he := (evaluation P).mp hpull
  change MvPolynomial.eval (Sum.elim (fun i => (z i).1) (fun i => (z i).2))
    (multihomogenize d p) = 0 at he
  rw [eval_multihomogenize, hz, homogeneousEval_affine] at he
  exact hx he

end SemaevGeometry.SchemeFibre

#print axioms SemaevGeometry.SchemeFibre.supportSet_zeroScheme_comap_eq_signedSumFibres
#print axioms SemaevGeometry.SchemeFibre.supportSet_zeroScheme_comap_eq_signedSumFibres_normalized
#print axioms SemaevGeometry.SchemeFibre.supportSet_zeroScheme_comap_eq_signedSumFibres_pow_normalized
#print axioms SemaevGeometry.SchemeFibre.section_ne_zero_of_normalized_projectiveEvaluation
