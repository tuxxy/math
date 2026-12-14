import CubicCost

/-! A mixed difference on three live coordinates detects one exact
support among the live variables. Fixed coordinates can take arbitrary
values. One monomial can account for at most one unordered triple. -/
namespace TernaryLWE.Extension
open MvPolynomial
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [DecidableEq σ]

def agrees (S : Finset σ) (x y : σ → F) : Prop := ∀ j ∈ S, y j = x j

def base (S : Finset σ) (x : σ → F) : σ → F := fun j => if j ∈ S then x j else 0

def test (i j k : σ) : Fn σ F →ₗ[F] Fn σ F :=
  (diff (unitRow i)).comp ((diff (unitRow j)).comp (diff (unitRow k)))

lemma test_apply (i j k : σ) (f : Fn σ F) : test i j k f =
    diff (unitRow i) (diff (unitRow j) (diff (unitRow k) f)) := rfl

lemma diff_eq {f g : Fn σ F} {S : Finset σ} {x : σ → F} {i : σ} (hi : i ∉ S)
    (eq : ∀ y, agrees S x y → f y = g y) :
    ∀ y, agrees S x y → diff (unitRow i) f y = diff (unitRow i) g y := by
  intro y hy
  have h : agrees S x (y + unitRow i) := by
    intro l hl
    have ne : l ≠ i := fun e => hi (e ▸ hl)
    simp [unitRow,ne,hy l hl]
  rw [diff_at,diff_at,eq _ h,eq _ hy]

lemma test_eq {f g : Fn σ F} {S : Finset σ} {x : σ → F} {i j k : σ}
    (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S)
    (eq : ∀ y, agrees S x y → f y = g y) :
    test i j k f (base S x) = test i j k g (base S x) :=
  diff_eq hi (diff_eq hj (diff_eq hk eq)) _ (fun l hl => by simp [base,hl])

lemma test_zero {d : σ →₀ ℕ} (a : F) (i j k : σ) (S : Finset σ) (x : σ → F)
    (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S)
    (miss : d.support \ S ≠ {i,j,k}) :
    test i j k (values (monomial d a)) (base S x) = 0 := by
  rw [test_apply]
  by_cases ki : k ∈ d.support
  · by_cases ji : j ∈ d.support
    · by_cases ii : i ∈ d.support
      · have extra : ¬d.support \ S ⊆ ({i,j,k} : Finset σ) := by
          intro h
          apply miss
          exact Finset.Subset.antisymm h (by
            simp [Finset.insert_subset_iff,ii,ji,ki,hi,hj,hk])
        obtain ⟨l,hl,ne⟩ := Finset.not_subset.mp extra
        obtain ⟨hd,hs⟩ := Finset.mem_sdiff.mp hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ne
        have vanish (y : σ → F) (hy : y l = 0) : values (monomial d a) y = 0 := by
          rw [values_at,eval_monomial,Finsupp.prod,
            Finset.prod_eq_zero hd (by rw [hy,zero_pow (Finsupp.mem_support_iff.mp hd)]),mul_zero]
        simp only [diff_at]
        simp [vanish,base,unitRow,hs,ne.1,ne.2.1,ne.2.2]
      · rw [commute,commute (unitRow i),missing _ _ ii,map_zero,map_zero,Pi.zero_apply]
    · rw [commute (unitRow j),missing _ _ ji,map_zero,map_zero,Pi.zero_apply]
  · rw [missing _ _ ki,map_zero,map_zero,Pi.zero_apply]

lemma support_test (p : MvPolynomial σ F) (i j k : σ) (S : Finset σ) (x : σ → F)
    (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S)
    (nz : test i j k (values p) (base S x) ≠ 0) :
    ({i,j,k} : Finset σ) ∈ p.support.image (fun d => d.support \ S) := by
  by_contra absent
  apply nz
  rw [← support_sum_monomial_coeff p,map_sum,map_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro d hd
  apply test_zero _ _ _ _ _ _ hi hj hk
  exact fun eq => absent (Finset.mem_image.mpr ⟨d,hd,eq⟩)

lemma test_low (p : MvPolynomial σ F) (hp : p.totalDegree ≤ 2) (i j k : σ) :
    test i j k (values p) = 0 := by
  have h := diff_below (unitRow i) (diff_below (unitRow j)
    (diff_below (unitRow k) (below_values (show p.totalDegree < 3 by omega))))
  simpa [test_apply,below] using h

variable [Fintype σ] [Fintype ι]

lemma mixed_at (a : σ → F) (b : F) (i j k : σ) (y : σ → F) :
    test i j k (values (sample a b)) y = 6 * a i * a j * a k := by
  have step (x : σ → F) (l : σ) :
      eval (x + unitRow l) (form a) = eval x (form a) + a l := by
    simp [form,mul_add,Finset.sum_add_distrib,unitRow,Pi.single_apply,mul_ite]
  simp only [test_apply,diff_at,values_at]
  simp only [sample,cube,map_sub,map_pow,eval_C,step]
  ring

def traceEq (A : ι → σ → F) (b : ι → F) (S : Finset σ) (x : σ → F)
    (p : MvPolynomial σ F) (c : ι → F) :=
  ∀ y, agrees S x y → values p y = ∑ h, c h * values (sample (A h) (b h)) y

def entry (A : ι → σ → F) (c : ι → F) (i j k : σ) :=
  ∑ h, c h * (A h i * A h j * A h k)

lemma trace_test (A : ι → σ → F) (b : ι → F) (S : Finset σ) (x : σ → F)
    (p : MvPolynomial σ F) (c : ι → F) (rep : traceEq A b S x p c)
    {i j k : σ} (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S) :
    test i j k (values p) (base S x) = 6 * entry A c i j k := by
  let f := ∑ h, c h • values (sample (A h) (b h))
  have eq (y : σ → F) (hy : agrees S x y) : values p y = f y := by
    rw [rep y hy]
    simp [f,Finset.sum_apply]
  rw [test_eq hi hj hk eq]
  simp only [f,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mixed_at,entry, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

end
end TernaryLWE.Extension
