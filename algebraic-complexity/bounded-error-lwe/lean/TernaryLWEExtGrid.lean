import TernaryLWEPolynomialFamily
import TernaryLWEConsequences

/-! Extension coefficients with the grid and the truncation exponent
held fixed. The ground field is F and the coefficient field is K. -/
namespace TernaryLWE.Ext
open MvPolynomial
noncomputable section

abbrev Grid (F σ K : Type) := (σ → F) → K
variable (F : Type) {σ ι K : Type} [Field F] [Field K] [Algebra F K]

def vals : MvPolynomial σ K →ₐ[K] Grid F σ K :=
  AlgHom.pi fun x : σ → F => aeval (algebraMap F K ∘ x)

@[simp] theorem vals_at (p : MvPolynomial σ K) (x : σ → F) :
    vals F p x = eval (algebraMap F K ∘ x) p := by
  change aeval _ p = _
  rw [aeval_eq_eval]

def level (d : ℕ) : Submodule K (Grid F σ K) :=
  if d = 0 then ⊥ else (restrictTotalDegree σ K (d-1)).map (vals F).toLinearMap

variable {F}

theorem mem_level {f : Grid F σ K} {k : ℕ} :
    f ∈ level F k ↔ f = 0 ∨ ∃ p : MvPolynomial σ K, p.totalDegree < k ∧ vals F p = f := by
  cases k with
  | zero => simp [level]
  | succ k =>
    rw [level,ite_eq_right (by omega),Nat.add_sub_cancel,Submodule.mem_map]
    simp only [mem_restrictTotalDegree,AlgHom.toLinearMap_apply,Nat.lt_succ_iff]
    exact ⟨Or.inr, fun h => h.elim (fun h => ⟨0,by simp, by simp [h]⟩) id⟩

theorem level_vals {p : MvPolynomial σ K} {k : ℕ} (h : p.totalDegree < k) :
    vals F p ∈ level F k := mem_level.mpr (Or.inr ⟨p,h,rfl⟩)

theorem level_mono {k l : ℕ} (h : k ≤ l) : (level F k : Submodule K (Grid F σ K)) ≤ level F l := by
  intro f hf
  rcases mem_level.mp hf with rfl | ⟨a,ha,rfl⟩
  · exact Submodule.zero_mem _
  exact level_vals (ha.trans_le h)

theorem level_mul {f g : Grid F σ K} {k l n : ℕ}
    (hf : f ∈ level F k) (hg : g ∈ level F l) (h : k+l ≤ n+1) :
    f*g ∈ level F n := by
  rcases mem_level.mp hf with rfl | ⟨a,ha,rfl⟩
  · simp
  rcases mem_level.mp hg with rfl | ⟨b,hb,rfl⟩
  · simp
  rw [← map_mul]
  exact level_vals ((totalDegree_mul a b).trans_lt (by omega))

variable (F) [Fintype σ]

def ax (a : σ → K) := vals F (form a)
def top (a : σ → K) := ax F a ^ 3

theorem ax_pow (a : σ → K) (d : ℕ) : ax F a ^ d ∈ level F (d+1) := by
  rw [ax,← map_pow]
  exact level_vals ((totalDegree_pow _ d).trans_lt
    ((Nat.mul_le_mul_left d (form_degree a)).trans_lt (by omega)))

variable [Fintype F] [ExpChar K (Fintype.card F)]

theorem ax_wrap (a : σ → K) :
    ax F a ^ Fintype.card F = ax F (fun j => a j ^ Fintype.card F) := by
  ext x
  rw [Pi.pow_apply]
  simp only [ax,vals_at,form,map_sum,map_mul,eval_C,eval_X,Function.comp_apply]
  rw [sum_pow_char]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,← map_pow,FiniteField.pow_card]

variable [Fintype ι] [DecidableEq ι]

def action (A : ι → σ → K) : (ι → Grid F σ K) →ₗ[K] Grid F σ K where
  toFun a := ∑ i, a i * top F (A i)
  map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

omit [Fintype F] [ExpChar K (Fintype.card F)] [DecidableEq ι] in
theorem action_apply (A : ι → σ → K) (a : ι → Grid F σ K) :
    action F A a = ∑ i, a i * top F (A i) := rfl

omit [Fintype F] [ExpChar K (Fintype.card F)] in
theorem action_single (A : ι → σ → K) (i : ι) (u : Grid F σ K) :
    action F A (Pi.single i u) = u * top F (A i) := by
  simp [action_apply,Pi.single_apply,ite_mul]

inductive Col (A : ι → σ → K) (t k : ℕ) : (ι → Grid F σ K) → Prop where
  | lower (a : ι → Grid F σ K) (h : ∀ i, a i ∈ level F k) : Col A t k a
  | pair (i j : ι) (u : Grid F σ K) (h : u ∈ level F (k+1-3)) :
    Col A t k (Pi.single i (u * top F (A j)) - Pi.single j (u * top F (A i)))
  | field (i : ι) (u : Grid F σ K) (h : u ∈ level F (k+1-2*t)) :
    Col A t k (Pi.single i (u * ax F (A i) ^ (2*t)))

def cols (A : ι → σ → K) (t k : ℕ) := Submodule.span K {u | Col F A t k u}

def Exact (A : ι → σ → K) (t k : ℕ) : Prop :=
  ∀ a : ι → Grid F σ K, (∀ i, a i ∈ level F (k+1)) →
    action F A a ∈ level F (k+3) → a ∈ cols F A t k

def Through (A : ι → σ → K) (t D : ℕ) := ∀ k, k+3 ≤ D → Exact F A t k

end
end TernaryLWE.Ext
