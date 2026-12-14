import OrdinaryTwo

/-! A determinant for the pair test. Symmetry and zero diagonal
are included as constant rows in the linear system. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

abbrev Five (σ : Type) := {u : σ × σ × σ × σ × σ // distinct5 u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2}
abbrev Tests (σ ι : Type) := (σ × σ × ι) ⊕ (σ × ι) ⊕ Five σ

def run5 (A : ι → σ → F) (c : Coeff σ ι F) : Tests σ ι → F
  | .inl (i,j,h) => c i j h - c j i h
  | .inr (.inl (i,h)) => c i i h
  | .inr (.inr ⟨(a,i,j,k,l),_⟩) => quint A c a i j k l

def test5 (A : ι → σ → F) : Coeff σ ι F →ₗ[F] (Tests σ ι → F) where
  toFun := run5 A
  map_add' c d := by
    funext u
    rcases u with ⟨i,j,h⟩|⟨i,h⟩|⟨⟨a,i,j,k,l⟩,_⟩
    · simp [run5]; abel
    · rfl
    simp only [run5,quint,Pi.add_apply,entry,add_mul,Finset.sum_add_distrib]
    abel
  map_smul' t c := by
    funext u
    rcases u with ⟨i,j,h⟩|⟨i,h⟩|⟨⟨a,i,j,k,l⟩,_⟩
    · simp [run5,mul_sub]
    · rfl
    simp only [run5,quint,Pi.smul_apply,entry,smul_eq_mul,RingHom.id_apply,
      mul_add,Finset.mul_sum,mul_assoc]

lemma rigid2_iff (A : ι → σ → F) : Rigid2 A ↔ ∀ c, test5 A c = 0 → c = 0 := by
  constructor
  · intro h c z
    have sym (i j) : c i j = c j i :=
      funext (fun u => sub_eq_zero.mp (congrFun z (.inl (i,j,u))))
    have v : vanish5 A c := fun a i j k l d => congrFun z (.inr (.inr ⟨(a,i,j,k,l),d⟩))
    funext i j
    by_cases ne : i = j
    · subst j
      exact funext fun u => congrFun z (.inr (.inl (i,u)))
    exact h c sym v i j ne
  intro h c sym v i j ne
  let d : Coeff σ ι F := fun i j => if i = j then 0 else c i j
  have z : test5 A d = 0 := by
    funext u
    change run5 A d u = 0
    rcases u with ⟨i,j,r⟩|⟨i,r⟩|⟨⟨a,i,j,k,l⟩,dis⟩
    · by_cases eq : i = j <;> simp [eq,d,run5,Ne.symm,sym i j]
    · simp [run5,d]
    have eq := v _ _ _ _ _ dis
    obtain ⟨ai,aj,ak,al,ij,ik,il,jk,jl,kl⟩ := dis
    simpa [run5,quint,d,ai,aj,ak,al,ij,ik,il,jk,jl,kl] using eq
  simpa [d,ne] using congrFun (congrFun (h d z) i) j

variable [Fintype σ] [DecidableEq σ]

lemma pair_column_poly (A : ι → σ → F) (s : σ) (c : Coeff σ ι F) :
    (fun x => test5 (replaceCol A s x) c) ∈ families F ι (Tests σ ι → F) 3 := by
  let R (i : ι) (j : σ) : MvPolynomial ι F := if j = s then X i else C (A i j)
  have bd (i j) : (R i j).totalDegree ≤ 1 := by unfold R; split <;> simp
  have re (i j) (x : ι → F) : eval x (R i j) = replaceCol A s x i j := by
    unfold R replaceCol
    split <;> simp
  have cell (v : ι → F) (i j k : σ) :
      (fun x => entry (replaceCol A s x) v i j k) ∈ families F ι F 3 := by
    apply scalar_as_family
    refine ⟨∑ h, C (v h) * (R h i * R h j * R h k),?_,?_⟩
    · apply totalDegree_finsetSum_le
      intro h _
      have := totalDegree_mul (R h i) (R h j)
      have := totalDegree_mul (R h i*R h j) (R h k)
      apply (totalDegree_mul _ _).trans
      have := bd h i
      have := bd h j
      have := bd h k
      simp only [totalDegree_C]
      omega
    intro x
    simp only [entry,map_sum,map_mul,eval_C,re]
  apply family_pi
  rintro (⟨i,j,h⟩|⟨i,h⟩|⟨⟨a,i,j,k,l⟩,_⟩)
  · exact family_const _
  · exact family_const _
  simp only [test5,LinearMap.coe_mk,AddHom.coe_mk,run5,quint]
  repeat' first | exact cell _ _ _ _ | apply Submodule.add_mem

variable [Fintype F] [DecidableEq F] {m : ℕ}

theorem pair_replace_count {A : Fin m → σ → F} (h : Rigid2 A) (s : σ) :
    Fintype.card F * count (fun x => ¬Rigid2 (replaceCol A s x)) ≤
      (Fintype.card σ * (Fintype.card σ * m) * 3) * Fintype.card (Fin m → F) := by
  have he : replaceCol A s (fun i => A i s) = A := by
    ext i j
    by_cases e : j = s <;> simp [replaceCol,e]
  obtain ⟨P,ep,bd,ok⟩ := family_det 3 (fun x => test5 (replaceCol A s x))
    (fun _ => (0 : F →ₗ[F] (Coeff σ (Fin m) F))) (pair_column_poly A s)
    (fun _ => family_const 0) (by simp) (fun i => A i s) (by
      rw [he]
      intro c z
      exact ⟨0,((rigid2_iff A).mp h c z).symm⟩)
  have nz : P ≠ 0 := by
    intro e
    simp [e] at ep
  have le : count (fun x => ¬Rigid2 (replaceCol A s x)) ≤ count (fun x => eval x P = 0) := by
    apply count_le
    intro x hx
    by_contra ne
    apply hx
    apply (rigid2_iff _).mpr
    intro c z
    obtain ⟨_,eq⟩ := ok x ne c z
    exact eq.symm
  have dd : P.totalDegree ≤ Fintype.card σ * (Fintype.card σ * m) * 3 := by
    simpa [Module.finrank_pi_fintype,Module.finrank_pi] using bd
  exact ((Nat.mul_le_mul_left _ le).trans (roots_count P nz)).trans (Nat.mul_le_mul_right _ dd)

end
end TernaryLWE.Extension.First
