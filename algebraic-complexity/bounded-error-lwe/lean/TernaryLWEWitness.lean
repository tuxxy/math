import TernaryLWESections
import TernaryLWESampling

/-! Explicit rank witnesses over the prime base field. An extension is
only used for Vandermonde labels. Expanding their coordinates increases
the block width by the degree of the label field. -/
namespace TernaryLWE
noncomputable section

variable {F K ι β : Type} [Field F] [Field K] [Algebra F K] [DecidableEq ι]
  {b p : ℕ}

def powers (B : Module.Basis (Fin b) F K) (p : ℕ) (u : K) :
    Fin p × Fin b → F := fun j => B.repr (u ^ j.1.val) j.2

theorem interpolate_axes (B : Module.Basis (Fin b) F K) (label : ι ↪ K)
    (E : Finset ι) (few : E.card ≤ p) (i : ι) (hi : i ∈ E) :
    ∃ z : Fin p × Fin b → F, ∀ j ∈ E,
      axis (powers B p (label j)) z = if j = i then 1 else 0 := by
  obtain ⟨φ,hφ⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F K).injective)
  have one : φ 1 = 1 := by
    simpa using DFunLike.congr_fun hφ 1
  let f : ι → K := fun j => if j = i then 1 else 0
  let P := Lagrange.interpolate E label f
  have node (j) (hj : j ∈ E) : P.eval (label j) = f j :=
    Lagrange.eval_interpolate_at_node f label.injective.injOn hj
  have nz : P ≠ 0 := by
    intro hz
    have := node i hi
    simp [hz,f] at this
  have hd : P.natDegree < p := ((Polynomial.natDegree_lt_iff_degree_lt nz).mpr
    (Lagrange.degree_interpolate_lt f label.injective.injOn)).trans_le few
  let z : Fin p × Fin b → F := fun j => φ (P.coeff j.1.val * B j.2)
  refine ⟨z,fun j hj => ?_⟩
  have inner (r : Fin p) : ∑ l : Fin b,
      powers B p (label j) (r,l) * z (r,l) = φ (P.coeff r.val * label j ^ r.val) := by
    have eq := congrArg (fun x => φ (P.coeff r.val * x)) (B.sum_repr (label j ^ r.val))
    simpa only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,powers,z] using eq
  have ev : ∑ r : Fin p, P.coeff r.val * label j ^ r.val = f j := by
    rw [Fin.sum_univ_eq_sum_range (fun r => P.coeff r * label j ^ r) p, ← node _ hj]
    have hz := congrArg (Polynomial.eval (label j)) (P.as_sum_range_C_mul_X_pow' hd).symm
    simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X] using hz
  simp only [axis,values_at,form,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  rw [Fintype.sum_prod_type]
  simp only [inner, ← map_sum, ev, f]
  split <;> simp [one]

variable [DecidableEq β] [Fintype β] [Fintype ι]

def triple (e : ι → Fin 3 → β) (i : ι) := Finset.univ.image (e i)

def incident (edge : ι → Finset β) (T : Finset β) (c : β) :=
  (inside edge T).filter fun i => c ∈ edge i

def width (edge : ι → Finset β) (D p : ℕ) :=
  ∀ T : Finset β, T.card ≤ D → ∀ c, (incident edge T c).card ≤ p

def witness (B : Module.Basis (Fin b) F K) (label : ι ↪ K)
    (edge : ι → Finset β) (p : ℕ) (i : ι) (j : β × Fin p × Fin b) : F :=
  if j.1 ∈ edge i then powers B p (label i) j.2 else 0

theorem witness_dirs (B : Module.Basis (Fin b) F K) (label : ι ↪ K)
    (e : ι → Fin 3 → β) {D : ℕ} (few : width (triple e) D p)
    (T : Finset β) (dt : T.card ≤ D) :
    Directions (witness B label (triple e) p) Prod.fst (triple e) (inside (triple e) T) := by
  intro i hi
  have pick (l : Fin 3) : i ∈ incident (triple e) T (e i l) :=
    Finset.mem_filter.mpr ⟨hi,Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
  choose z hz using fun l => interpolate_axes B label _ (few T dt (e i l)) i (pick l)
  let w : Fin 3 → β × Fin p × Fin b → F :=
    fun l j => if j.1 = e i l then z l j.2 else 0
  have eval (j) (hj : j ∈ inside (triple e) T) (l : Fin 3) :
      axis (witness B label (triple e) p j) (w l) = if j = i then 1 else 0 := by
    simp only [axis,values_at,form,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (e i l)]
    · by_cases yes : e i l ∈ triple e j
      · have step := hz l j (Finset.mem_filter.mpr ⟨hj,yes⟩)
        simpa [w,witness,yes,axis,form] using step
      · have ne : j ≠ i := by
          rintro rfl
          exact yes (Finset.mem_image_of_mem _ (Finset.mem_univ l))
        simp [witness,yes,ne]
    · intro c _ ne
      simp [w,ne]
    · simp
  refine ⟨w,?_,fun l => by simpa using eval i hi l,fun j hj ne l => by simpa [ne] using eval j hj l⟩
  intro c hc
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hc
  refine ⟨l,?_⟩
  intro j hj
  exact ite_eq_right (by simpa using hj)

variable [Fintype F] [DecidableEq F] [CharP F (Fintype.card F)]

theorem witness_exact (B : Module.Basis (Fin b) F K) (label : ι ↪ K)
    (e : ι → Fin 3 → β) {D t : ℕ} (hq : Fintype.card F = 2*t+3)
    (few : width (triple e) D p) :
    ExactThrough (witness B label (triple e) p) t D := by
  apply block_exactness D t hq _ _ (witness_dirs B label e few)
  · intro j
    exact Finset.card_image_le.trans (by simp)
  · intro i j hj
    simp [witness,hj]

end
end TernaryLWE
