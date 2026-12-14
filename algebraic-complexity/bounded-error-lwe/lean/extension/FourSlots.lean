import RankReduction

/-! The leading relation of order one is a symmetric four-linear
form in the columns, each paired with its multiplier coefficients. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

abbrev PairCol (ι F : Type) := (ι → F) × (ι → F)

def together (A : ι → σ → F) (c : σ → ι → F) (i : σ) : PairCol ι F :=
  (fun h => A h i, c i)

def quad (a b c d : PairCol ι F) : F :=
  ∑ h, (a.2 h*b.1 h*c.1 h*d.1 h + a.1 h*b.2 h*c.1 h*d.1 h +
    a.1 h*b.1 h*c.2 h*d.1 h + a.1 h*b.1 h*c.1 h*d.2 h)

def Apart (i j k l : σ) := i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

def Rigid (A : ι → σ → F) :=
  ∀ c : σ → ι → F, (∀ i j k l, Apart i j k l →
    quad (together A c i) (together A c j) (together A c k) (together A c l) = 0) → c = 0

def blend [Fintype τ] (u : τ → F) (a : τ → PairCol ι F) : PairCol ι F :=
  (fun h => ∑ i, u i * (a i).1 h, fun h => ∑ i, u i * (a i).2 h)

lemma rotate (a b c d : PairCol ι F) : quad a b c d = quad b c d a := by
  apply Finset.sum_congr rfl
  intro h _
  ring

lemma blend_one [Fintype τ] (u : τ → F) (a : τ → PairCol ι F) (b c d : PairCol ι F)
    (z : ∀ i, quad (a i) b c d = 0) : quad (blend u a) b c d = 0 := by
  have eq : quad (blend u a) b c d = ∑ i, u i * quad (a i) b c d := by
    simp only [quad,blend,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm (f:=fun i h => u i * _)]
    apply Finset.sum_congr rfl
    intro h _
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp [eq,z]

lemma blend_four [Fintype τ] (u : τ → F) (a b c d : τ → PairCol ι F)
    (z : ∀ i j k l, quad (a i) (b j) (c k) (d l) = 0) :
    quad (blend u a) (blend u b) (blend u c) (blend u d) = 0 := by
  apply blend_one
  intro i
  rw [rotate]
  apply blend_one
  intro j
  rw [rotate]
  apply blend_one
  intro k
  rw [rotate]
  apply blend_one
  intro l
  rw [rotate]
  exact z i j k l

lemma map_quad [Algebra F K] (a b c d : PairCol ι F) :
    let up := fun p : PairCol ι F => (algebraMap F K ∘ p.1, algebraMap F K ∘ p.2)
    algebraMap F K (quad a b c d) = quad (up a) (up b) (up c) (up d) := by
  simp [quad]

lemma quartic_cancel [Fintype σ] [DecidableEq σ] {L : Finset σ → Prop}
    {A : ι → σ → F} {b : ι → F} {x : σ → F} {c : Table σ ι F}
    (h : Fall L A b x 1 c) (six : (6:F) ≠ 0) (nz : ∀ i, x i ≠ 0)
    {i j k l : σ} (dis : Apart i j k l) (ok : L {i,j,k,l}) :
    let p := together A (fun r => (x r)⁻¹ • c {r})
    quad (p i) (p j) (p k) (p l) = 0 := by
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := dis
  let U : Finset σ := {i,j,k,l}
  have z := h.cancel U ok (by simp [U,ij,ik,il,jk,jl,kl])
  let g (T : Finset σ) := alt U (col A b x T (c T))
  have sub : ∑ T, g T = ∑ T ∈ ({ {i},{j},{k},{l} } : Finset (Finset σ)), g T := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro T _ out
    by_cases zero : c T = 0
    · simp [g,zero]
    apply alt_col_miss
    obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp (h.layer T zero).2
    simpa [U] using out
  change alt U (∑ T, col A b x T (c T)) = 0 at z
  rw [map_sum,sub] at z
  simp only [Finset.sum_insert (by simp [ij,ik,il] : ({i} : Finset σ) ∉ ({ {j},{k},{l} } : Finset (Finset σ))),
    Finset.sum_insert (by simp [jk,jl] : ({j} : Finset σ) ∉ ({ {k},{l} } : Finset (Finset σ))),
    Finset.sum_insert (by simp [kl] : ({k} : Finset σ) ∉ ({ {l} } : Finset (Finset σ))),
    Finset.sum_singleton] at z
  have single (r u v w : σ) (e : U = insert u (insert v (insert w {r})))
      (d : Apart r u v w) : g {r} = 6 * (x u * x v * x w) * entry A (c {r}) u v w := by
    unfold g
    obtain ⟨ru,rv,rw',uv,uw,vw⟩ := d
    rw [e,alt_col _ (by simp [Ne.symm ru]) (by simp [Ne.symm rv]) (by simp [Ne.symm rw']) uv uw vw]
    simp
  rw [single i j k l (by ext r; simp only [U,Finset.mem_insert,Finset.mem_singleton]; tauto) ⟨ij,ik,il,jk,jl,kl⟩,
      single j i k l (by ext r; simp only [U,Finset.mem_insert,Finset.mem_singleton]; tauto) ⟨ij.symm,jk,jl,ik,il,kl⟩,
      single k i j l (by ext r; simp only [U,Finset.mem_insert,Finset.mem_singleton]; tauto) ⟨ik.symm,jk.symm,kl,ij,il,jl⟩,
      single l i j k rfl ⟨il.symm,jl.symm,kl.symm,ij,ik,jk⟩] at z
  have nzp : 6*x i*x j*x k*x l ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero six (nz _)) (nz _)) (nz _)) (nz _)
  apply mul_left_cancel₀ nzp
  rw [mul_zero,← z]
  simp only [quad,together,Pi.smul_apply,smul_eq_mul,entry,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have zi := nz i
  have zj := nz j
  have zk := nz k
  have zl := nz l
  field_simp
  ring

end
end TernaryLWE.Extension.First
