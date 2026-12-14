import WideSupport

/-! Literal bounded-error equations. The field equations are always
present. Choosing the whole field for a secret coordinate adds no
constraint there. The small ternary system simulates each allowed
input at its own degree. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype σ] [Fintype τ]


def input (a : σ → F) (b : F) (E : Finset F) : MvPolynomial σ F :=
  ∏ r ∈ E, (form a - C b + C r)

def system [Fintype F] (A : ι → σ → F) (b : ι → F) (E : ι → Finset F) (S : σ → Finset F) :=
  Set.range (fun i => input (A i) (b i) (E i)) ∪
  Set.range (fun j => gridEquation (S j) j) ∪
  Set.range (gridEquation (Finset.univ : Finset F) : σ → MvPolynomial σ F)

lemma input_iff (a : σ → F) (b : F) (E : Finset F) (x : σ → F) :
    eval x (input a b E) = 0 ↔ b - eval x (form a) ∈ E := by
  simp only [input,map_prod,Finset.prod_eq_zero_iff,map_add,map_sub,eval_C]
  constructor
  · rintro ⟨r,h,e⟩
    rwa [show b - eval x (form a) = r by linear_combination -e]
  exact fun h => ⟨_,h,by ring⟩

lemma input_degree (a : σ → F) (b : F) (E : Finset F) :
    (input a b E).totalDegree ≤ E.card := by
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (show (∑ _ ∈ E, (1:ℕ)) ≤ E.card by simp)
  apply Finset.sum_le_sum
  intro r _
  exact (totalDegree_add _ _).trans
    (max_le ((totalDegree_sub _ _).trans (max_le (form_degree _) (by simp))) (by simp))

variable [DecidableEq F]

lemma ternary_input (hF : (ternary F).card = 3) (a : σ → F) (b : F) :
    input a b (ternary F) = sample a b := by
  have ne : (1:F) ≠ -1 := by
    intro eq
    simp [ternary,eq.symm] at hF
  simp [input,ternary,ne,sample,cube]
  ring

lemma input_dvd (hF : (ternary F).card = 3) (a : σ → F) (b : F)
    {E : Finset F} (ok : ternary F ⊆ E) : sample a b ∣ input a b E := by
  rw [← ternary_input hF]
  exact Finset.prod_dvd_prod_of_subset _ _ _ ok

omit [Fintype σ] in
lemma grid_dvd {S : Finset F} (ok : ternary F ⊆ S) (j : σ) :
    gridEquation (ternary F) j ∣ gridEquation S j :=
  Finset.prod_dvd_prod_of_subset _ _ _ ok

omit [Fintype σ] [DecidableEq F] in
lemma pay_dvd {I : Set (MvPolynomial σ F)} {p f : MvPolynomial σ F} {D : ℕ}
    (seed : f ∈ I) (div : f ∣ p) (le : p.totalDegree ≤ D) : p ∈ cappedSpace I D := by
  obtain ⟨u,rfl⟩ := div
  rw [mul_comm] at le ⊢
  by_cases hu : u = 0
  · simp [hu]
  by_cases hf : f = 0
  · simp [hf]
  apply mul_mem_cappedSpace _ le
  apply mem_cappedSpace_of_input seed
  rw [totalDegree_mul_of_isDomain hu hf] at le
  omega

variable {A : ι → σ → F} {b : ι → F} {E : ι → Finset F} {S : σ → Finset F}

theorem simulate [Fintype F] (hF : (ternary F).card = 3)
    (he : ∀ i, ternary F ⊆ E i) (hs : ∀ j, ternary F ⊆ S j) (D : ℕ) :
    cappedSpace (system A b E S) D ≤ cappedSpace (augmented A b) D := by
  apply cappedSpace_le
  · rintro f ((⟨i,rfl⟩|⟨j,rfl⟩)|⟨j,rfl⟩) le
    · exact pay_dvd (Or.inl ⟨i,rfl⟩) (input_dvd hF _ _ (he i)) le
    · exact pay_dvd (Or.inr ⟨j,rfl⟩) (grid_dvd (hs j) j) le
    exact pay_dvd (Or.inr ⟨j,rfl⟩) (grid_dvd (Finset.subset_univ _) j) le
  exact fun _ _ h => mul_mem_cappedSpace h

omit [DecidableEq F] in
lemma project_input (e : τ ↪ σ) (a : σ → F) (y : F) (U : Finset F) :
    killCompl e.injective (input a y U) = input (a ∘ e) y U := by
  simp only [input,map_prod,map_add,map_sub,killCompl_C,kill_form]

variable [DecidableEq σ]

def active (a : σ → F) := Finset.univ.filter (fun i => a i ≠ 0)

lemma vars_input (a : σ → F) (y : F) (U : Finset F) :
    (input a y U).vars ⊆ active a := by
  intro j hj
  obtain ⟨r,_,h⟩ := Finset.mem_biUnion.mp (vars_prod _ hj)
  have v : j ∈ (form a).vars := by
    have := vars_add_subset _ _ h
    simp only [vars_C,Finset.union_empty] at this
    simpa using (vars_sub_subset _ this)
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ v)
  have eq : j = k := by simpa using (vars_mul _ _ hk)
  subst k
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he => by simp [he] at hk⟩

omit [DecidableEq σ] in
theorem active_small {q s : ℕ} [CharP F q] (a : σ → F) (y : F) (U : Finset F)
    (lt : U.card < q) (pos : 0 < s) (h : s ≤ U.card)
    (small : ∀ e ∈ (input a y U).support, e.support.card < s) :
    (active a).card < s := by
  by_contra! big
  obtain ⟨T,sub,sz⟩ := Finset.exists_subset_card_eq big
  have ok : ∀ i ∈ T, a i ≠ 0 := fun _ h => (Finset.mem_filter.mp (sub h)).2
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (sz.symm ▸ pos : 0 < T.card)
  let P := ∏ r ∈ U, (Polynomial.X - Polynomial.C (-r))
  have dg : P.natDegree = U.card := by
    unfold P
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)]
    simp
  have nz : P ≠ 0 := by intro z; simp [z] at dg; omega
  obtain ⟨e,mem,inc⟩ := affine_support a y ⟨i,ok i hi⟩ P nz dg lt T ok (by omega)
  have eq : Polynomial.aeval (form a - C y) P = input a y U := by
    simp [P,input,algebraMap_eq]
  rw [eq] at mem
  exact (small e mem).not_ge (sz.symm.trans_le (Finset.card_le_card inc))

end
end TernaryLWE.Extension.Wide
