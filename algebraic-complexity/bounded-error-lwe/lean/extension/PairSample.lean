import PairPack

/-! No packed selection can be rigid if two external coordinates
have a nonzero pair coefficient on a complete cancellation. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

def PairOn [DecidableEq σ] (A : ι → σ → F) (S : Finset σ) :=
  ∃ a b, a ∉ S ∧ b ∉ S ∧ a ≠ b ∧ ∃ c : Coeff σ ι F, (∀ i j, c i j = c j i) ∧ c a b ≠ 0 ∧
    OnFive A c (insert a (insert b S))

def GoodPairs (v : τ → ι → K) := Rigid2 (fun h i => v i h)

variable [Algebra F K] {N b : ℕ}

lemma no_pair_embedding [Nontrivial τ] [Fintype σ] [DecidableEq σ]
    (B : Module.Basis (Fin b) F K)
    {A : ι → σ → F} {S : Finset σ} (bad : PairOn A S) (e : Fin N × Fin b ↪ σ)
    (inside : ∀ i, e i ∈ S) : ¬∃ g : τ ↪ Fin N, GoodPairs ((makeK B e A).1 ∘ g) := by
  obtain ⟨a,d,na,nd,ad,c,sym,nz,h⟩ := bad
  rintro ⟨g,good⟩
  let U := insert a (insert d S)
  let A' := fun i j => algebraMap F K (A i j)
  let c' : Coeff σ ι K := fun i j h => algebraMap F K (c i j h)
  have ss (i j) : c' i j = c' j i := by simp [c',sym i j]
  have z : OnFive A' c' U := by
    intro a ha i hi j hj k hk l hl dis
    simpa [quint,entry,A',c'] using congrArg (algebraMap F K) (h a ha i hi j hj k hk l hl dis)
  let p := fun i (r : Fin b) => e (g i,r)
  let w := fun i j => ∑ r, if j = p i r then B r else 0
  have mem {i j} (nz : w i j ≠ 0) : ∃ r, j = p i r := by
    by_contra! h
    exact nz (by simp [w,h])
  have sub {i j} (nz : w i j ≠ 0) : j ∈ S := by
    obtain ⟨r,rfl⟩ := mem nz
    exact inside _
  have sep : separate U w := by
    refine ⟨fun i j ne => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (sub ne)),?_⟩
    intro i j ij l il jl
    obtain ⟨r,er⟩ := mem il
    obtain ⟨s,es⟩ := mem jl
    exact ij (g.injective (congrArg Prod.fst (e.injective (er.symm.trans es))))
  have away (i) : w i a = 0 ∧ w i d = 0 :=
    ⟨Classical.byContradiction (fun h => na (sub h)),Classical.byContradiction (fun h => nd (sub h))⟩
  have rig : Rigid2 (fun h i => linA A' h (w i)) := by
    have eq : (fun h i => linA A' h (w i)) = (fun h i => (makeK B e A).1 (g i) h) := by
      funext h i
      rw [apply_K]
      simp only [linA,w,Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [ite_mul,A',p]
    rw [eq]
    exact good
  have zero := read_pair ss z (a:=a) (b:=d) (by simp [U]) (by simp [U]) ad w sep away rig
  apply nz
  funext u
  apply (algebraMap F K).injective
  rw [Pi.zero_apply,map_zero]
  exact congrFun zero u

variable [Fintype τ] [DecidableEq τ] [Fintype K] [DecidableEq K] {m n : ℕ}

omit [Algebra F K] in
lemma boost_pair [Nonempty τ] {v : τ → Fin m → K} (h : GoodPairs v) (hn : 3 ≤ n)
    (wide : 4*Fintype.card τ ≤ N) (sub : N ≤ n)
    (rows : m ≤ n^3) (field : n^10 ≤ Fintype.card K) :
    n^N * count (fun y : Fin N → Fin m → K => ¬∃ g : τ ↪ Fin N, GoodPairs (y ∘ g)) ≤
      Fintype.card (Fin N → Fin m → K) := by
  have test (u : τ → Fin m → K) (ok : GoodPairs u) (i : τ) :
      n^4 * count (fun a => ¬GoodPairs (Function.update u i a)) ≤ Fintype.card (Fin m → K) := by
    let A := fun h j => u j h
    have eq (a : Fin m → K) : (fun h j => Function.update u i a j h) = replaceCol A i a := by
      ext h j
      by_cases hj : j = i <;> simp [replaceCol,hj,A]
    simp only [GoodPairs,eq]
    have big : n^4 * (Fintype.card τ * (Fintype.card τ * m) * 3) ≤ Fintype.card K := by
      calc
        _ ≤ n^4 * (n * (n * n^3) * n) := by gcongr <;> omega
        _ = n^10 := by ring
        _ ≤ _ := field
    have le := pair_replace_count (A:=A) ok i
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=K))
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ le).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ big)
  have bd := amplify (π:=Fin N) GoodPairs h (by rw [Fintype.card_fin]; omega) (n^4) test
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
