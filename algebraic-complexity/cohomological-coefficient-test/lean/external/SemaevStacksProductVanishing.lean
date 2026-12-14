module

public import SemaevStacksFoldBox
public import StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.Cohomology
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.ExternalTensorProductQuasicoherent

/-!
# Vanishing for a product with several negative-degree factors

The Künneth isomorphism implies that a factor with zero global sections
contributes only in positive degree. For the signed-component bundle after
diagonalization, at least `k` such factors force vanishing below degree `k`.
-/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.CechKunneth
open scoped TensorProduct

universe u

variable {K : Type u} [Field K]

private theorem foldProduct_isProper (X : Over (Spec (.of K))) [IsProper X.hom] (n : ℕ) :
    IsProper (foldProduct X n).hom := by
  induction n with
  | zero => change IsProper (𝟙 (Spec (.of K))); infer_instance
  | succ n ih =>
    let : IsProper (foldProduct X n).hom := ih
    change IsProper (pullback.fst X.hom (foldProduct X n).hom ≫ X.hom)
    infer_instance

/-- An invertible coefficient sheaf is quasi-coherent. -/
theorem quasicoherent_of_invertible {X : Scheme.{u}} (F : X.Modules)
    (hF : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property F) : F.IsQuasicoherent := by
  let : Stacks.Ample.IsInvertibleModule X F :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp hF
  exact Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule F

private theorem foldBox_isQuasicoherent_of_invertible (X : Over (Spec (.of K)))
    {n : ℕ} (F : Fin n → X.left.Modules)
    (hF : ∀ i, Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.property (F i)) :
    (foldBox X F).IsQuasicoherent := by
  induction n with
  | zero =>
    exact Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit (Spec (.of K))
  | succ n ih =>
    let _ := quasicoherent_of_invertible _ (hF 0)
    let _ := ih (fun i => F i.succ) (fun i => hF i.succ)
    exact isQuasicoherent_externalTensorProduct X.hom (foldProduct X n).hom (F 0)
      (foldBox X (fun i => F i.succ))

private theorem card_subtype_fin_succ {n : ℕ} (p : Fin (n+1) → Prop) [DecidablePred p] :
    Fintype.card {i // p i} = (if p 0 then 1 else 0) + Fintype.card {i : Fin n // p i.succ} := by
  rw [Fintype.card_subtype p, Fintype.card_subtype (fun i : Fin n => p i.succ)]
  simpa only [Finset.sum_boole, Nat.cast_id] using
    Fin.sum_univ_succ (fun i => if p i then (1 : ℕ) else 0)

/-- An external product has no cohomology in degrees below the number of factors
whose zeroth cohomology vanishes. -/
theorem isZero_cohomologyOverField_foldBox_below (X : Over (Spec (.of K))) [IsProper X.hom]
    {n : ℕ} (F : Fin n → X.left.Modules)
    (hF : ∀ i, Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.property (F i))
    (p : Fin n → Prop) [DecidablePred p]
    (zero : ∀ i, p i → IsZero (cohomologyOverField K X.hom (F i) 0))
    {q : ℕ} (lt : q < Fintype.card {i // p i}) :
    IsZero (cohomologyOverField K (foldProduct X n).hom (foldBox X F) q) := by
  induction n generalizing q with
  | zero => simp at lt
  | succ n ih =>
    have count := card_subtype_fin_succ p
    let T := foldProduct X n
    let Ftail : Fin n → X.left.Modules := fun i => F i.succ
    let bundle := foldBox X Ftail
    let _ : IsProper T.hom := foldProduct_isProper X n
    let _ : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    let _ : CompactSpace T.left := QuasiCompact.compactSpace_of_compactSpace T.hom
    let _ : X.left.IsSeparated := by
      constructor
      rw [← terminal.comp_from X.hom]
      infer_instance
    let _ : T.left.IsSeparated := foldProduct_left_isSeparated X n
    let _ : (F 0).IsQuasicoherent := quasicoherent_of_invertible _ (hF 0)
    let _ : bundle.IsQuasicoherent := foldBox_isQuasicoherent_of_invertible X Ftail (fun i => hF i.succ)
    let equivalence := kunnethIsoOfAffineDiagonal K X.hom T.hom (F 0) bundle q
    apply ModuleCat.isZero_iff_subsingleton.mpr
    change Subsingleton (cohomologyK (pullback.fst X.hom T.hom ≫ X.hom)
      (externalTensorProduct X.hom T.hom (F 0) bundle) q)
    let _ (pq : {ab : ℕ × ℕ // ab.1 + ab.2 = q}) : Subsingleton
        (cohomologyK X.hom (F 0) pq.1.1 ⊗[K] cohomologyK T.hom bundle pq.1.2) := by
      have total := pq.2
      by_cases first : p 0
      · by_cases degreeZero : pq.1.1 = 0
        · have zeroFactor : IsZero (cohomologyOverField K X.hom (F 0) pq.1.1) :=
            degreeZero.symm ▸ zero 0 first
          let _ : Subsingleton (cohomologyK X.hom (F 0) pq.1.1) :=
            ModuleCat.isZero_iff_subsingleton.mp zeroFactor
          exact (TensorProduct.uniqueLeft (R := K)).instSubsingleton
        · have ltTail : pq.1.2 < Fintype.card {i : Fin n // p i.succ} := by
            rw [ite_eq_left first] at count
            omega
          let _ : Subsingleton (cohomologyK T.hom bundle pq.1.2) :=
            ModuleCat.isZero_iff_subsingleton.mp
              (ih Ftail (fun i => hF i.succ) (fun i => p i.succ) (fun i => zero i.succ) ltTail)
          exact (TensorProduct.uniqueRight (R := K)).instSubsingleton
      · have ltTail : pq.1.2 < Fintype.card {i : Fin n // p i.succ} := by
          rw [ite_eq_right first, zero_add] at count
          omega
        let _ : Subsingleton (cohomologyK T.hom bundle pq.1.2) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (ih Ftail (fun i => hF i.succ) (fun i => p i.succ) (fun i => zero i.succ) ltTail)
        exact (TensorProduct.uniqueRight (R := K)).instSubsingleton
    exact equivalence.injective.subsingleton


end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.isZero_cohomologyOverField_foldBox_below
