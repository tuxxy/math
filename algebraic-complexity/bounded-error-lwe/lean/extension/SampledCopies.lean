import Amplify

/-! On a fixed set of bN coordinates combine disjoint groups of b
columns over a field extension. A nonzero multiplier in any one
component survives the packing because the weights form a basis. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

def ActiveOn (A : ι → σ → F) (S : Finset σ) : Prop :=
  ∃ c : σ → ι → F, (∀ i ∈ S, c i ≠ 0) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, Apart i j k l →
      quad (together A c i) (together A c j) (together A c k) (together A c l) = 0

def GoodCols (v : τ → ι → K) := Rigid (fun h i => v i h)

def flipEquiv (X Y Z : Type) : (X → Y → Z) ≃ (Y → X → Z) :=
  ⟨Function.swap,Function.swap,fun _ => rfl,fun _ => rfl⟩

variable [Algebra F K] {N b : ℕ}

def makeK (B : Module.Basis (Fin b) F K) (e : Fin N × Fin b ↪ σ) :
    (ι → σ → F) ≃ (Fin N → ι → K) × (rest e → ι → F) :=
  let step := (flipEquiv ι σ F).trans (splitOff e)
  let col := (flipEquiv (Fin b) ι F).trans (Equiv.piCongrRight (fun _ => B.equivFun.symm.toEquiv))
  let pack := (Equiv.curry (Fin N) (Fin b) (ι → F)).trans (Equiv.piCongrRight (fun _ => col))
  step.trans (Equiv.prodCongr pack (Equiv.refl _))

omit [Fintype ι] in
lemma apply_K (B : Module.Basis (Fin b) F K) (e : Fin N × Fin b ↪ σ)
    (A : ι → σ → F) (i : Fin N) (h : ι) :
    (makeK B e A).1 i h = ∑ j, B j * algebraMap F K (A h (e (i,j))) := by
  change B.equivFun.symm (fun j => A h (e (i,j))) = _
  rw [B.equivFun_symm_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def,mul_comm]

lemma no_embedding [Nonempty τ] (B : Module.Basis (Fin b) F K) (hb : 0 < b)
    {A : ι → σ → F} {S : Finset σ} (bad : ActiveOn A S) (e : Fin N × Fin b ↪ σ)
    (inside : ∀ i, e i ∈ S) : ¬∃ g : τ ↪ Fin N, GoodCols ((makeK B e A).1 ∘ g) := by
  obtain ⟨c,all,h⟩ := bad
  rintro ⟨g,good⟩
  let p (i : τ) (j : Fin b) := e (g i,j)
  let z (i : τ) (j : Fin b) : PairCol ι K :=
    (fun h => algebraMap F K (A h (p i j)),fun h => algebraMap F K (c (p i j) h))
  let C (i : τ) (h : ι) := B.equivFun.symm (fun j => c (p i j) h)
  let R (h : ι) (i : τ) := (makeK B e A).1 (g i) h
  have eq (i : τ) : together R C i = blend B (z i) := by
    apply Prod.ext
    · funext h
      exact apply_K B e A _ h
    funext h
    change B.equivFun.symm (fun j => c (p i j) h) = ∑ j, B j * algebraMap F K (c (p i j) h)
    rw [B.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def,mul_comm]
  have zero : C = 0 := by
    apply (show Rigid R from good) C
    intro i j k l dis
    rw [eq,eq,eq,eq]
    apply blend_four
    intro a b' d f
    have ne {i j : τ} (h : i ≠ j) (a b' : Fin b) : p i a ≠ p j b' :=
      fun r => h (g.injective (congrArg Prod.fst (e.injective r)))
    obtain ⟨ij,ik,il,jk,jl,kl⟩ := dis
    have val := h (p i a) (inside _) (p j b') (inside _) (p k d) (inside _) (p l f) (inside _)
      ⟨ne ij _ _,ne ik _ _,ne il _ _,ne jk _ _,ne jl _ _,ne kl _ _⟩
    have mapped := congrArg (algebraMap F K) val
    rw [map_quad,map_zero] at mapped
    exact mapped
  let i := Classical.arbitrary τ
  let j : Fin b := ⟨0,hb⟩
  apply all (p i j) (inside _)
  funext h
  have out := congrArg B.equivFun (congrFun (congrFun zero i) h)
  change B.equivFun (B.equivFun.symm (fun j => c (p i j) h)) = B.equivFun 0 at out
  rw [LinearEquiv.apply_symm_apply,map_zero] at out
  exact congrFun out j

variable [Fintype τ] [DecidableEq τ] [Fintype K] [DecidableEq K] {m n : ℕ}

omit [Algebra F K] in
lemma boost [Nonempty τ] {v : τ → Fin m → K} (h : GoodCols v) (hn : 3 ≤ n)
    (wide : 4*Fintype.card τ ≤ N) (sub : N ≤ n)
    (rows : m ≤ n^3) (field : n^10 ≤ Fintype.card K) :
    n^N * count (fun y : Fin N → Fin m → K => ¬∃ g : τ ↪ Fin N, GoodCols (y ∘ g)) ≤
      Fintype.card (Fin N → Fin m → K) := by
  have test (u : τ → Fin m → K) (ok : GoodCols u) (i : τ) :
      n^4 * count (fun a => ¬GoodCols (Function.update u i a)) ≤ Fintype.card (Fin m → K) := by
    let A := fun h j => u j h
    have eq (a : Fin m → K) : (fun h j => Function.update u i a j h) = replaceCol A i a := by
      ext h j
      by_cases hj : j = i <;> simp [replaceCol,hj,A]
    simp only [GoodCols,eq]
    have big : n^4 * (Fintype.card τ * m * 3) ≤ Fintype.card K := by
      calc
        _ ≤ n^4 * (n * n^3 * n) := by gcongr; omega
        _ = n^9 := by ring
        _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by decide : 9 ≤ 10)).trans field
    have le := replace_count (A:=A) ok i
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=K))
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ le).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ big)
  have bd := amplify (π:=Fin N) GoodCols h (by rw [Fintype.card_fin]; omega) (n^4) test
  rw [Fintype.card_fin,← pow_mul] at bd
  let t := Fintype.card τ
  have cost : N^t * (2^t*t) * n^N ≤ n^(4*(N-t)) := by
    by_cases hz : t = 0
    · simp [hz]
    have one : t ≤ n^t := (show t ≤ n by unfold t; omega).trans (Nat.le_self_pow hz n)
    calc
      _ ≤ n^t * (n^t*n^t) * n^N := by gcongr; omega
      _ = n^(t+(t+t)+N) := by simp only [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold t; omega)
  have empty := Fintype.card_pos (α:=τ)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N^t * (2^t*t) by
    have : 0 < t := by unfold t; omega
    have : 0 < N := by omega
    positivity)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ cost).trans bd

end
end TernaryLWE.Extension.First
