import TernaryLWEAsymptotic

/-!
# Degree and proof size for random ternary-error LWE

See TernaryLWE.asymptotic_bounds for the sampling theorem, TernaryLWE.Bounds
for the simultaneous event, and TernaryLWE.Bounds.script for its application
to explicit polynomial-calculus lists. The newest line comes first in a list.
-/
namespace TernaryLWE
open MvPolynomial SemaevLastFall
noncomputable section

variable {F σ ι : Type} [Field F]

/-- A line may cite any earlier line, with no charge for fan-out. -/
inductive Script (I : Set (MvPolynomial σ F)) : List (MvPolynomial σ F) → Prop
  | start : Script I []
  | input {rows p} (prev : Script I rows) (seed : p ∈ I) : Script I (p :: rows)
  | combine {rows p q} (prev : Script I rows) (hp : p ∈ rows) (hq : q ∈ rows)
      (a b : F) : Script I ((a • p + b • q) :: rows)
  | multiply {rows p} (prev : Script I rows) (hp : p ∈ rows) (i : σ) :
      Script I ((X i * p) :: rows)

theorem Script.covers {I : Set (MvPolynomial σ F)} {rows : List (MvPolynomial σ F)}
    (valid : Script I rows) (all : List (MvPolynomial σ F)) (sub : rows ⊆ all) :
    ∀ p ∈ rows, Proof I all p := by
  induction valid with
  | start => simp
  | input prev seed ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact .seed seed
    exact ih (fun _ hm => sub (List.mem_cons_of_mem _ hm)) p h
  | combine prev hp hq a b ih =>
    have old := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact .add (.smul a (old _ hp)) (.smul b (old _ hq))
    exact old p h
  | multiply prev hp i ih =>
    have old := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact Derivable.mul i (sub (List.mem_cons_of_mem _ hp)) (old _ hp)
    exact old p h

variable [Fintype F] [Fintype σ] [DecidableEq σ] [DecidableEq F]
    {A : ι → σ → F} {D : ℕ}

theorem Bounds.script (good : Bounds A D) (b : ι → F) {rows : List (MvPolynomial σ F)}
    (valid : Script (system A b) rows) {p : MvPolynomial σ F}
    (appears : p ∈ rows) (nz : p ≠ 0) (target : p.totalDegree ≤ 2) :
    2 ^ ((D+1)/2-3) ≤ (large ((D+1)/2) rows).card ∧ 2 ^ ((D+1)/2-3) ≤ size rows :=
  good.expanded b rows p (valid.covers rows (fun _ h => h) p appears) nz target

theorem Bounds.exponential (good : Bounds A D) (hd : 12 ≤ D) (b : ι → F)
    {rows : List (MvPolynomial σ F)} (valid : Script (system A b) rows)
    {p : MvPolynomial σ F} (appears : p ∈ rows) (nz : p ≠ 0) (target : p.totalDegree ≤ 2) :
    2^(D/4) ≤ size rows :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : D/4 ≤ (D+1)/2-3)).trans
    (good.script b valid appears nz target).2

end
end TernaryLWE
