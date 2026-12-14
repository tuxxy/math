module

public import SemaevSchemeFibre
public import SemaevStacksFoldBox

/-!
# Finite powers as iterated scheme pullbacks

The projection formulas identify the Picard classes on the categorical
power with those on the recursively constructed external tensor product.
-/

public noncomputable section

namespace SemaevGeometry.SchemeFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open SemaevGeometry.StacksProduct

universe u

variable {K : Type u} [Field K] (X : Over (Spec (CommRingCat.of K)))

private def foldProj (n : ℕ) (i : Fin n) : foldProduct X n ⟶ X :=
  Over.homMk (foldProjection X i) (foldProjection_over X n i)

private theorem foldProductSuccIso_inv_fst (n : ℕ) :
    (foldProductSuccIso X n).inv ≫ foldProj X (n+1) 0 = prod.fst := by
  apply Over.OverMorphism.ext
  exact Over.prodLeftIsoPullback_hom_fst _ _

private lemma foldProductSuccIso_inv_proj_succ (n : ℕ) (i : Fin n) :
    (foldProductSuccIso X n).inv ≫ foldProj X (n+1) i.succ = prod.snd ≫ foldProj X n i := by
  apply Over.OverMorphism.ext
  exact Over.prodLeftIsoPullback_hom_snd_assoc _ _ _

/-- The categorical power of the matrix-map construction, as a fold of scheme pullbacks. -/
def powerIsoFold : (n : ℕ) → power X n ≅ foldProduct X n
  | 0 => powerZeroIso X ≪≫ (CartesianMonoidalCategory.isTerminalTensorUnit
      (C := Over (Spec (CommRingCat.of K)))).uniqueUpToIso (Over.mkIdTerminal (X := Spec (.of K)))
  | n + 1 => powerSuccIso X n ≪≫ prod.mapIso (Iso.refl X) (powerIsoFold n) ≪≫
      (foldProductSuccIso X n).symm

private theorem powerIsoFold_hom_proj (n : ℕ) (i : Fin n) :
    (powerIsoFold X n).hom ≫ foldProj X n i = Pi.π (fun _ : Fin n => X) i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · change ((powerSuccIso X n).hom ≫ prod.map (𝟙 X) (powerIsoFold X n).hom ≫
          (foldProductSuccIso X n).inv) ≫ foldProj X (n+1) 0 = _
      simp only [Category.assoc, foldProductSuccIso_inv_fst, prod.map_fst, Category.comp_id,
        powerSuccIso_hom_fst]
    · intro j
      change ((powerSuccIso X n).hom ≫ prod.map (𝟙 X) (powerIsoFold X n).hom ≫
          (foldProductSuccIso X n).inv) ≫ foldProj X (n+1) j.succ = _
      simp only [Category.assoc, foldProductSuccIso_inv_proj_succ, prod.map_snd_assoc, ih,
        powerSuccIso_hom_snd_π]

/-- Each coordinate projection is preserved by the comparison isomorphism. -/
theorem powerIsoFold_left_projection (n : ℕ) (i : Fin n) :
    (powerIsoFold X n).hom.left ≫ foldProjection X i = (Pi.π (fun _ : Fin n => X) i).left :=
  congrArg Over.Hom.left (powerIsoFold_hom_proj X n i)

end SemaevGeometry.SchemeFibre

#print axioms SemaevGeometry.SchemeFibre.powerIsoFold_left_projection
