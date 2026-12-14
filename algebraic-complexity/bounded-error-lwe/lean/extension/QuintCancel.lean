import PairRate

/-! On a complete five-set the alternating face coefficient is the
ten-term pair test times a nonzero common factor. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable [DecidableEq σ]

lemma pair_eq {a b i j : σ} :
    ({a,b} : Finset σ) = {i,j} ↔ (a = i ∨ a = j) ∧ (b = i ∨ b = j) ∧
      (i = a ∨ i = b) ∧ (j = a ∨ j = b) := by
  rw [Finset.Subset.antisymm_iff]
  simp [Finset.insert_subset_iff,and_assoc]

lemma ten_terms (g : Finset σ → F) {a i j k l : σ} (dis : distinct5 a i j k l)
    (out : ∀ T, g T ≠ 0 → T.card = 2 ∧ T ⊆ {a,i,j,k,l}) [Fintype σ] :
    ∑ T, g T = g {a,i} + g {a,j} + g {a,k} + g {a,l} + g {i,j} + g {i,k} + g {i,l} + g {j,k} + g {j,l} + g {k,l} := by
  obtain ⟨ai,aj,ak,al,ij,ik,il,jk,jl,kl⟩ := dis
  let U : Finset σ := {a,i,j,k,l}
  let D : Finset (Finset σ) := {{a,i},{a,j},{a,k},{a,l},{i,j},{i,k},{i,l},{j,k},{j,l},{k,l}}
  have count : D.card = 10 := by
    simp [D,Finset.card_insert_of_notMem,pair_eq,ai,aj,ak,al,ij,ik,il,jk,jl,kl,ai.symm,aj.symm,ak.symm,al.symm,ij.symm,ik.symm,il.symm,jk.symm,jl.symm,kl.symm]
  have sub : D ⊆ U.powersetCard 2 := by
    simp [D,U,Finset.insert_subset_iff,Finset.mem_powersetCard,ai,aj,ak,al,ij,ik,il,jk,jl,kl]
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [count,Finset.card_powersetCard,show U.card = 5 by simp [U,ai,aj,ak,al,ij,ik,il,jk,jl,kl]]
    decide)
  have reduce : ∑ T, g T = ∑ T ∈ D, g T := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro T _ miss
    by_contra ne
    rw [eq] at miss
    exact miss (Finset.mem_powersetCard.mpr ⟨(out _ ne).2,(out _ ne).1⟩)
  rw [reduce]
  simp [D,Finset.sum_insert,pair_eq,ai,aj,ak,al,ij,ik,il,jk,jl,kl,ai.symm,aj.symm,ak.symm,al.symm,ij.symm,ik.symm,il.symm,jk.symm,jl.symm,kl.symm,add_assoc]

variable [Fintype σ] {A : ι → σ → F} {b : ι → F} {x : σ → F} {c : Table σ ι F}

def scaledPair (x : σ → F) (c : Table σ ι F) : Coeff σ ι F :=
  fun i j => (x i*x j)⁻¹ • c {i,j}

set_option maxHeartbeats 800000 in
lemma quint_cancel (six : (6:F) ≠ 0) (nz : ∀ i, x i ≠ 0)
    (layer : ∀ T, c T ≠ 0 → T.card = 2)
    {a i j k l : σ} (dis : distinct5 a i j k l)
    (z : alt {a,i,j,k,l} (render A b x c) = 0) :
    quint A (scaledPair x c) a i j k l = 0 := by
  let U : Finset σ := {a,i,j,k,l}
  let g (T : Finset σ) := alt U (col A b x T (c T))
  have out (T) (ne : g T ≠ 0) : T.card = 2 ∧ T ⊆ {a,i,j,k,l} := by
    refine ⟨layer _ (fun h => ne (by simp [g,h])),?_⟩
    exact Classical.byContradiction (fun h => ne (alt_col_miss _ h))
  change alt U (∑ T, col A b x T (c T)) = 0 at z
  rw [map_sum,ten_terms g dis out] at z
  obtain ⟨ai,aj,ak,al,ij,ik,il,jk,jl,kl⟩ := dis
  let f := -(6:F)*x a*x i*x j*x k*x l
  have step (p q u v w : σ) (eq : U = insert u (insert v (insert w {p,q})))
      (ord : distinct5 p q u v w)
      (prod : f = -(6:F)*x p*x q*x u*x v*x w) :
      g {p,q} = f * entry A (scaledPair x c p q) u v w := by
    obtain ⟨pq,pu,pv,pw,qu,qv,qw,uv,uw,vw⟩ := ord
    unfold g
    rw [eq,alt_col _ (by simp [pu.symm,qu.symm]) (by simp [pv.symm,qv.symm])
      (by simp [pw.symm,qw.symm]) uv uw vw,prod]
    simp only [Finset.card_insert_of_notMem (by simp [pq] : p ∉ ({q} : Finset σ)),
      Finset.card_singleton,entry,scaledPair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    have hp := nz p
    have hq := nz q
    field_simp
    ring
  rw [step a i j k l (by ext; simp [U]; tauto)
        ⟨ai,aj,ak,al,ij,ik,il,jk,jl,kl⟩ (by unfold f; ring),
      step a j i k l (by ext; simp [U]; tauto)
        ⟨aj,ai,ak,al,ij.symm,jk,jl,ik,il,kl⟩ (by unfold f; ring),
      step a k i j l (by ext; simp [U]; tauto)
        ⟨ak,ai,aj,al,ik.symm,jk.symm,kl,ij,il,jl⟩ (by unfold f; ring),
      step a l i j k (by ext; simp [U]; tauto)
        ⟨al,ai,aj,ak,il.symm,jl.symm,kl.symm,ij,ik,jk⟩ (by unfold f; ring),
      step i j a k l (by ext; simp [U]; tauto)
        ⟨ij,ai.symm,ik,il,aj.symm,jk,jl,ak,al,kl⟩ (by unfold f; ring),
      step i k a j l (by ext; simp [U]; tauto)
        ⟨ik,ai.symm,ij,il,ak.symm,jk.symm,kl,aj,al,jl⟩ (by unfold f; ring),
      step i l a j k (by ext; simp [U]; tauto)
        ⟨il,ai.symm,ij,ik,al.symm,jl.symm,kl.symm,aj,ak,jk⟩ (by unfold f; ring),
      step j k a i l (by ext; simp [U]; tauto)
        ⟨jk,aj.symm,ij.symm,jl,ak.symm,ik.symm,kl,ai,al,il⟩ (by unfold f; ring),
      step j l a i k (by ext; simp [U]; tauto)
        ⟨jl,aj.symm,ij.symm,jk,al.symm,il.symm,kl.symm,ai,ak,ik⟩ (by unfold f; ring),
      step k l a i j (by ext; simp [U])
        ⟨kl,ak.symm,ik.symm,jk.symm,al.symm,il.symm,jl.symm,ai,aj,ij⟩ (by unfold f; ring)] at z
  have non : f ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr six) (nz a)) (nz i)) (nz j)) (nz k)) (nz l)
  apply mul_left_cancel₀ non
  simpa only [quint,mul_add,mul_zero] using z

end
end TernaryLWE.Extension.First
