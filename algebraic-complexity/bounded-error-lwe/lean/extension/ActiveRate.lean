import SampledCopies

/-! No chosen linear-size set can support an everywhere active
relation on its complete collection of four-element subsets. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable [Fintype F] [Fintype K] [DecidableEq K] [Algebra F K]
  [Fintype τ] [DecidableEq τ] [Nonempty τ] {N b n m a : ℕ}

theorem active_bound (B : Module.Basis (Fin b) F K) (hb : 0 < b)
    {v : τ → Fin m → K} (h : GoodCols v) (hn : 3 ≤ n)
    (wide : 4*Fintype.card τ ≤ N) (sub : N ≤ n)
    (rows : m ≤ n^3) (field : n^10 ≤ Fintype.card K)
    (S : Finset (Fin n)) :
    n^N * count (fun A : Fin m → Fin n → F => N*b ≤ S.card ∧ ActiveOn A S) ≤
      Fintype.card (Fin m → Fin n → F) := by
  by_cases size : N*b ≤ S.card
  · obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin N × Fin b) ≤ Fintype.card ↥S by simpa)
    let e : Fin N × Fin b ↪ Fin n := ⟨fun p => (u p).val,fun _ _ h => u.injective (Subtype.ext h)⟩
    let bad := fun y : Fin N → Fin m → K => ¬∃ g : τ ↪ Fin N, GoodCols (y ∘ g)
    have bd : n^N * count bad ≤ Fintype.card (Fin N → Fin m → K) :=
      boost h hn wide sub rows field
    have est (u : rest e → Fin m → F) : n^N * count bad ≤ Fintype.card (Fin N → Fin m → K) := bd
    let flip := (makeK (ι:=Fin m) B e).trans (Equiv.prodComm _ _)
    apply change_count flip (fun z => bad z.2) _
      (product_est (fun _ => bad) _ est)
    intro A fail
    exact no_embedding (τ:=τ) B hb fail.2 e (fun i => (u i).property)
  simp [size,count_sum]

def LargeActive (b N : ℕ) (A : Fin m → Fin n → F) :=
  ∃ S : Finset (Fin n), N*b ≤ S.card ∧ ActiveOn A S

theorem uniform_active (B : Module.Basis (Fin b) F K) (hb : 0 < b)
    {v : τ → Fin m → K} (h : GoodCols v) (hn : 3 ≤ n)
    (wide : 4*Fintype.card τ ≤ N) (sub : N ≤ n)
    (rows : m ≤ n^3) (field : n^10 ≤ Fintype.card K)
    (absorb : 2^n * n^a ≤ n^N) :
    n^a * count (LargeActive (F:=F) (m:=m) (n:=n) b N) ≤
      Fintype.card (Fin m → Fin n → F) := by
  have est := union_est (LargeActive (F:=F) (m:=m) (n:=n) b N)
    (fun (S : Finset (Fin n)) A => N*b ≤ S.card ∧ ActiveOn A S) _ _ (fun _ hx => hx)
    (active_bound B hb h hn wide sub rows field)
  rw [Fintype.card_finset,Fintype.card_fin] at est
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by positivity)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ absorb).trans est

end
end TernaryLWE.Extension.First
