import TernaryLWESampleGap

/-! A small subset of random equations cannot imply a quadratic, even
with unlimited derivation degree. We track sample use separately from
the degree of a derivation. -/
namespace TernaryLWE.Extension
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [Fintype ι] [DecidableEq F]

omit [Fintype σ] [Fintype ι] [DecidableEq F] in
lemma linear_subst (v : σ → MvPolynomial ι F) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (p : MvPolynomial σ F) : (aeval v p).totalDegree ≤ p.totalDegree := by
  calc
    _ = (∑ a ∈ p.support, aeval v (monomial a (p.coeff a))).totalDegree := by
      rw [← map_sum, support_sum_monomial_coeff]
    _ ≤ _ := by
      apply totalDegree_finsetSum_le
      intro a ha
      rw [aeval_monomial, algebraMap_eq]
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add, Finsupp.prod]
      apply (totalDegree_finsetProd _ _).trans
      apply le_trans _ (le_totalDegree ha)
      exact Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hv i)).trans (by simp))

/-- If every response vector can be prescribed, the solution set is
a determining set for degree at most two. The affine slice passes through
an arbitrary point, with response values as its coordinates. -/
theorem quadratic_zero (three : (ternary F).card = 3)
    (A : ι → σ → F) (onto : Function.Surjective (response A)) (b : ι → F)
    (p : MvPolynomial σ F) (hp : p.totalDegree ≤ 2)
    (van : ∀ x, solves A b x → eval x p = 0) : p = 0 := by
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => ternary F)
  · intro j
    exact (degreeOf_le_totalDegree _ _).trans_lt (by omega)
  intro x _
  choose u hu using fun i : ι => onto (unitRow i)
  let t := b - response A x
  let v : σ → MvPolynomial ι F := fun j =>
    C (x j) + ∑ i, C (u i j) * (C (t i) - X i)
  have hv (j : σ) : (v j).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub _ _).trans (by simp))
  have ev (y : ι → F) : eval y (aeval v p) = eval (fun j => eval y (v j)) p := by
    simpa only [aeval_eq_eval] using comp_aeval_apply v (aeval y) p
  have zero : aeval v p = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => ternary F)
    · intro i
      exact (degreeOf_le_totalDegree _ _).trans_lt
        ((linear_subst _ hv _).trans_lt (by omega))
    intro y hy
    rw [ev]
    apply van
    rw [is_error]
    intro i
    have eq : response A (fun j => eval y (v j)) i =
        response A x i + ∑ l, response A (u l) i * (t l - y l) := by
      simp only [response, v, map_add, map_sum, map_mul, map_sub, eval_C, eval_X,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (j : σ) (l : ι) =>
        A i j * (u l j * (t l - y l)))]
    rw [eq]
    have ry : ∑ l, response A (u l) i * (t l - y l) = t i - y i := by
      simp [hu, unitRow, Pi.single_apply, ite_mul]
    rw [ry, show b i - (response A x i + (t i - y i)) = y i by
      simp only [t,Pi.sub_apply]; ring]
    exact hy i
  have h := ev t
  simpa [zero, v] using h.symm

variable [Fintype F] [DecidableEq ι]

omit [Fintype ι] [DecidableEq F] in
/-- Every equation in the list vanishes on the solutions of a single
subsystem. Each sample input contributes its displayed expansion to the bill. -/
theorem used_rows {A : ι → σ → F} {b : ι → F} {rows : List (MvPolynomial σ F)}
    (valid : Script (system A b) rows) (cost : ℕ)
    (dense : ∀ i, cost ≤ (sample (A i) (b i)).support.card) :
    ∃ S : Finset ι, S.card * cost ≤ size rows ∧
      ∀ x, (∀ i ∈ S, eval x (sample (A i) (b i)) = 0) →
        ∀ p ∈ rows, eval x p = 0 := by
  induction valid with
  | start => exact ⟨∅,by simp [size],by simp⟩
  | @input rows p _ seed ih =>
    obtain ⟨S,hs,h⟩ := ih
    rcases seed with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · refine ⟨insert i S,?_,?_⟩
      · apply (Nat.mul_le_mul_right _ (Finset.card_insert_le i S)).trans
        rw [Nat.add_mul, one_mul, add_comm]
        exact Nat.add_le_add (dense i) hs
      · intro x hx p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact hx i (by simp)
        exact h x (fun j hj => hx j (Finset.mem_insert_of_mem hj)) p hp
    · refine ⟨S,hs.trans (Nat.le_add_left _ _),?_⟩
      intro x hx p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact eval_gridEquation_eq_zero _ _ _ (Finset.mem_univ _)
      exact h x hx p hp
  | combine _ hp hq a b ih =>
    obtain ⟨S,hs,h⟩ := ih
    refine ⟨S,hs.trans (Nat.le_add_left _ _),?_⟩
    intro x hx p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · simp [smul_eq_C_mul, h x hx _ hp, h x hx _ hq]
    exact h x hx p hm
  | multiply _ hp i ih =>
    obtain ⟨S,hs,h⟩ := ih
    refine ⟨S,hs.trans (Nat.le_add_left _ _),?_⟩
    intro x hx p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · simp [h x hx _ hp]
    exact h x hx p hm

/-- Every subsystem of at most r labels has an onto response map. -/
def LocalSurj (A : ι → σ → F) (r : ℕ) :=
  ∀ S : Finset ι, S.card ≤ r →
    Function.Surjective (response (fun i : S => A i.val))

omit [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F] in
theorem use_bound {A : ι → σ → F} {r : ℕ} (localRank : LocalSurj A r)
    [DecidableEq F] (three : (ternary F).card = 3) (b : ι → F) {p : MvPolynomial σ F}
    (nz : p ≠ 0) (deg : p.totalDegree ≤ 2) (S : Finset ι)
    (forces : ∀ x, (∀ i ∈ S, eval x (sample (A i) (b i)) = 0) → eval x p = 0) :
    r < S.card := by
  by_contra! h
  apply nz
  apply quadratic_zero three _ (localRank S h) (fun i : S => b i.val) p deg
  exact fun x hx => forces x (fun i hi => hx ⟨i,hi⟩)

omit [Fintype ι] in
theorem size_from_use {A : ι → σ → F} {r : ℕ} (localRank : LocalSurj A r)
    (three : (ternary F).card = 3) (b : ι → F) {rows : List (MvPolynomial σ F)}
    (valid : Script (system A b) rows) {p : MvPolynomial σ F}
    (appears : p ∈ rows) (nz : p ≠ 0) (deg : p.totalDegree ≤ 2) {cost : ℕ}
    (dense : ∀ i, cost ≤ (sample (A i) (b i)).support.card) :
    (r+1)*cost ≤ size rows := by
  obtain ⟨S,hs,h⟩ := used_rows valid cost dense
  have more := use_bound localRank three b nz deg S (fun x hx => h x hx p appears)
  exact (Nat.mul_le_mul_right _ more).trans hs

end
end TernaryLWE.Extension
