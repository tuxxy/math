import TernaryLWERestriction
import TernaryLWEFilteredClosure
import LWEImports

/-! The filtration on the full field grid.
Level k is strict: the zero-th level is zero. Functions on the grid
implement reduction by all field equations, even above the field size. -/

namespace TernaryLWE
open MvPolynomial SemaevLastFall TernaryLWEFilteredClosure
noncomputable section

abbrev Fn (σ F : Type) := (σ → F) → F
variable {F σ ι : Type} [Field F]

def values : MvPolynomial σ F →ₐ[F] Fn σ F :=
  AlgHom.pi (fun x : σ → F => aeval x)

@[simp] theorem values_at (p : MvPolynomial σ F) (x : σ → F) :
    values p x = eval x p := by
  change aeval x p = _
  rw [aeval_eq_eval]

def below (k : ℕ) : Submodule F (Fn σ F) :=
  if k = 0 then ⊥ else (restrictTotalDegree σ F (k-1)).map values.toLinearMap

theorem mem_below {f : Fn σ F} {k : ℕ} :
    f ∈ below k ↔ f = 0 ∨ ∃ p : MvPolynomial σ F, p.totalDegree < k ∧ values p = f := by
  cases k with
  | zero => simp [below]
  | succ k =>
    rw [below, ite_eq_right (by omega), Nat.add_sub_cancel, Submodule.mem_map]
    simp only [mem_restrictTotalDegree, AlgHom.toLinearMap_apply, Nat.lt_succ_iff]
    exact ⟨Or.inr, fun h => h.elim (fun h => ⟨0,by simp, by simp [h]⟩) id⟩

theorem below_values {p : MvPolynomial σ F} {k : ℕ} (h : p.totalDegree < k) :
    values p ∈ below k := mem_below.mpr (Or.inr ⟨p,h,rfl⟩)

theorem below_mono {k l : ℕ} (h : k ≤ l) : (below k : Submodule F (Fn σ F)) ≤ below l := by
  intro f hf
  rcases mem_below.mp hf with rfl | ⟨a, ha, rfl⟩
  · exact Submodule.zero_mem _
  exact below_values (ha.trans_le h)

theorem below_mul {f g : Fn σ F} {k l n : ℕ}
    (hf : f ∈ below k) (hg : g ∈ below l) (h : k+l ≤ n+1) :
    f*g ∈ below n := by
  rcases mem_below.mp hf with rfl | ⟨a, ha, rfl⟩
  · simp
  rcases mem_below.mp hg with rfl | ⟨b, hb, rfl⟩
  · simp
  rw [← map_mul]
  exact below_values ((totalDegree_mul a b).trans_lt (by omega))

theorem below_pow_sub {x : MvPolynomial σ F} (hx : x.totalDegree ≤ 1) (b : F) (n : ℕ) :
    ((x-C b)^n - x^n).totalDegree ≤ n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have eq : (x-C b)^(n+1+1) - x^(n+1+1) =
          ((x-C b)^(n+1)-x^(n+1))*x - (x-C b)^(n+1)*C b := by
        rw [pow_succ _ (n+1), pow_succ _ (n+1)]
        ring
      rw [eq]
      have hd : (x-C b).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le hx (by simp))
      apply (totalDegree_sub _ _).trans
      refine max_le ((totalDegree_mul _ _).trans (by omega)) ((totalDegree_mul _ _).trans ?_)
      have ht := (totalDegree_pow (x-C b) (n+1)).trans (Nat.mul_le_mul_left _ hd)
      rw [totalDegree_C]
      omega

variable [Fintype σ]

def lead (a : σ → F) := values (form a ^ 3)
def cubic (a : σ → F) (b : F) := values (sample a b)

theorem cubic_delta (a : σ → F) (b : F) : lead a - cubic a b ∈ below 3 := by
  rw [lead, cubic, ← map_sub]
  apply below_values
  rw [sample, cube, show form a ^ 3 - ((form a-C b)^3 - (form a-C b)) =
    (form a-C b) - ((form a-C b)^3 - form a^3) by ring]
  exact (totalDegree_sub _ _).trans_lt (max_lt
    ((totalDegree_sub _ _).trans_lt (max_lt (by have := form_degree a; omega) (by simp)))
    ((below_pow_sub (form_degree a) b 3).trans_lt (by decide)))

/-- The extra single-row syzygy when the field equations enter the cap. -/
def annihilator (a : σ → F) (b : F) (t : ℕ) :=
  ∑ j ∈ Finset.range (t+1), ((form a - C b)^2)^j

theorem annihilator_zero [Fintype F] (a : σ → F) (b : F) {t : ℕ}
    (hq : Fintype.card F = 2*t+3) : values (annihilator a b t) * cubic a b = 0 := by
  rw [cubic, ← map_mul]
  ext x
  let y := form a - C b
  have eq : annihilator a b t * sample a b = y^(2*t+3) - y := by
    change (∑ j ∈ Finset.range (t+1), (y^2)^j) * (y^3-y) = _
    rw [show y^3-y = (y^2-1)*y by ring, ← mul_assoc, geom_sum_mul, ← pow_mul,
      show 2*t+3 = 2*(t+1)+1 by omega, pow_succ]
    ring
  rw [eq, values_at, map_sub, map_pow, ← hq, FiniteField.pow_card, sub_self]
  rfl

theorem annihilator_delta (a : σ → F) (b : F) (t : ℕ) :
    values (form a ^ (2*t)) - values (annihilator a b t) ∈ below (2*t) := by
  cases t with
  | zero => simp [annihilator]
  | succ t =>
    let y := form a - C b
    rw [← map_sub, annihilator, Finset.sum_range_succ, ← pow_mul]
    apply below_values
    rw [show form a ^ (2*(t+1)) - ((∑ j ∈ Finset.range (t+1), (y^2)^j) + y^(2*(t+1))) =
      - (y^(2*(t+1))-form a^(2*(t+1))) - ∑ j ∈ Finset.range (t+1), (y^2)^j by ring]
    apply (totalDegree_sub _ _).trans_lt
    apply max_lt
    · rw [totalDegree_neg]
      exact (below_pow_sub (form_degree a) b _).trans_lt (by omega)
    · apply lt_of_le_of_lt (b := 2*t) _ (by omega)
      apply totalDegree_finsetSum_le
      intro j hj
      rw [← pow_mul]
      have hd : y.totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (form_degree _) (by simp))
      have hj' := Finset.mem_range.mp hj
      exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hd).trans (by omega))

end
end TernaryLWE
