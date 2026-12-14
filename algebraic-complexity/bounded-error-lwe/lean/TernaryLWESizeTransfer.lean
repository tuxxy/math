import TernaryLWEBasis

/-! A finite theorem for the original uniform row law. It suffices to
bound ordinary degree failure at the smaller dimensions and larger row
counts. Neither a projected distribution nor a fixed basis is assumed. -/

namespace TernaryLWE
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

abbrev Dead (mask : σ → Bool) := {i // ¬ mask i = true}

def splitRows (mask : σ → Bool) : (ι → σ → F) ≃
    (ι → Live mask → F) × (ι → Dead mask → F) :=
  let e := (Equiv.sumCompl (fun i => mask i = true)).symm
  let row := (Equiv.arrowCongr e (Equiv.refl F)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  (Equiv.piCongrRight (fun _ : ι => row)).trans
    (Equiv.arrowProdEquivProdArrow ι (fun _ => Live mask → F) (fun _ => Dead mask → F))

theorem projected_transfer (mask : σ → Bool) (D u v : ℕ)
    (h : v * count (augEasy (F := F) (τ := Live mask) (ι := ι) D) ≤
      u * Fintype.card (ι → Live mask → F)) :
    v * count (fun A : ι → σ → F => Fails D A mask) ≤ u * Fintype.card (ι → σ → F) := by
  let e := splitRows (F := F) (ι := ι) mask
  let src := {A : ι → σ → F // Fails D A mask}
  let dst := {A : ι → Live mask → F // augEasy D A} × (ι → Dead mask → F)
  let f : src → dst := fun A => (⟨(e A.val).1,A.property.2⟩,(e A.val).2)
  have he : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    apply e.injective
    exact Prod.ext (congrArg (fun z : dst => z.1.val) heq) (congrArg (fun z : dst => z.2) heq)
  have card : Nat.card src ≤ Nat.card {A : ι → Live mask → F // augEasy D A}
      * Nat.card (ι → Dead mask → F) :=
    (Nat.card_le_card_of_injective f he).trans_eq (Nat.card_prod _ _)
  rw [count_eq] at h
  rw [count_eq, Fintype.card_congr e, Fintype.card_prod]
  apply (Nat.mul_le_mul_left v card).trans
  rw [← mul_assoc, ← mul_assoc, Nat.card_eq_fintype_card (α := ι → Dead mask → F)]
  exact Nat.mul_le_mul_right _ h

/-- Failure probabilities are ratios of integer counts. The degree
estimate u/v is for iid uniform rows, on r live coordinates and m+r
rows. The short-proof probability is at most 32 u/v. -/
theorem proof_size_transfer
    (hF : (ternary F).card = 3) (hn : 64 ≤ Fintype.card σ)
    (D u v : ℕ) (hD : 5 ≤ D) (fits : (D+1)/2 ≤ Fintype.card σ)
    (degree : ∀ (τ : Type) [Fintype τ] [DecidableEq τ],
      Fintype.card σ / 4 ≤ Fintype.card τ → Fintype.card τ ≤ Fintype.card σ →
      v * count (easy (F := F) (ι := τ ⊕ ι) (τ := τ) D) ≤ u * Fintype.card (τ ⊕ ι → τ → F)) :
    v * count (Short (F := F) (ι := ι) (σ := σ) ((D+1)/2)) ≤
      32 * u * Fintype.card (ι → σ → F) := by
  rw [show 32*u = 16*(2*u) by omega]
  apply average _ (Fails D) _ _ _ (many_masks hF hn D _ (by omega) fits (by omega))
  intro mask
  by_cases enough : Fintype.card σ / 4 ≤ Fintype.card (Live mask)
  · apply projected_transfer
    exact augmented_transfer hF D u v (by omega)
      (degree (Live mask) enough (Fintype.card_le_of_injective _ (emb mask).injective))
  · simp [count, Fails, enough]

omit [Fintype ι] [DecidableEq ι] in
theorem proof_size_of_good {A : ι → σ → F} {s : ℕ} (h : ¬Short s A)
    (b : ι → F) (rows : List (MvPolynomial σ F)) (p : MvPolynomial σ F)
    (proof : Proof (system A b) rows p) (nz : p ≠ 0) (low : p.totalDegree ≤ 2) :
    2 ^ (s-3) ≤ (large s rows).card ∧ 2 ^ (s-3) ≤ size rows := by
  have largeCard : 2 ^ (s-3) ≤ (large s rows).card :=
    le_of_not_gt fun lt => h ⟨b, rows, p, proof, nz, low, lt⟩
  exact ⟨largeCard,largeCard.trans (large_le_size _ _)⟩

end
end TernaryLWE
