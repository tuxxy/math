import FourSlots

/-! Copy an ordinary degree-four witness five times. Summing on four
distinct copies recovers an ordinary relation among the cubes. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable [Fintype σ] [DecidableEq ι] {t r : ℕ}

lemma ordinary {A : ι → σ → F} (exact1 : ExactAt A t 1) (ht : 1 ≤ t)
    (w : ι → σ → F) (z : ∀ y : σ → F, ∑ h, (∑ i, y i * w h i) *
      (∑ i, y i * A h i)^3 = 0) : ∀ h i, w h i = 0 := by
  let a := fun h => axis (w h)
  have he : act (lead ∘ A) a = 0 := by
    ext y
    simpa [act_apply,a,lead_eq,axis,form,Finset.sum_apply,mul_comm] using z y
  have ha := exact1 a (fun h => by simpa [a] using axis_pow (w h) 1)
    (by rw [he]; exact Submodule.zero_mem _)
  have small : Submodule.span F {u | Boundary A t 1 u} ≤
      Submodule.pi Set.univ (fun _ => below 1) := by
    apply Submodule.span_le.mpr
    intro v hv
    change Boundary _ _ _ _ at hv
    cases hv with
    | lower _ h => exact fun i _ => h i
    | pair _ _ u h =>
      have hz : u = 0 := by simpa [below] using h
      rw [hz]; simp
    | field _ u h =>
      have hz : u = 0 := by simpa [below, show 1+1-2*t = 0 by omega] using h
      rw [hz]; simp
  intro h i
  have hz : diff (unitRow i) (axis (w h)) = 0 := by
    simpa [below,a] using diff_below (unitRow i) (small ha h (Set.mem_univ _))
  have ev := congrFun hz 0
  simpa [diff_at,axis,form,unitRow,Pi.single_apply,mul_ite] using ev

variable [Algebra F K]

lemma ordinary_up {A : ι → σ → F} (exact1 : ExactAt A t 1) (ht : 1 ≤ t)
    (B : Module.Basis (Fin r) F K) (w : ι → σ → K)
    (z : ∀ y : σ → K, ∑ h, (∑ i, y i * w h i) *
      (∑ i, y i * algebraMap F K (A h i))^3 = 0) : ∀ h i, w h i = 0 := by
  classical
  intro h i
  apply B.ext_elem
  intro j
  rw [map_zero,Finsupp.zero_apply]
  apply ordinary exact1 ht (fun h i => B.coord j (w h i)) _ h i
  intro y
  have eq := congrArg (B.coord j) (z (algebraMap F K ∘ y))
  rw [map_sum,map_zero] at eq
  simp only [Function.comp_apply,← map_mul,← map_pow,← map_sum (algebraMap F K)] at eq
  have he (h : ι) : B.coord j ((∑ i, algebraMap F K (y i) * w h i) *
      algebraMap F K ((∑ i, y i * A h i)^3)) =
      (∑ i, y i * B.coord j (w h i)) * (∑ i, y i * A h i)^3 := by
    rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    simp only [← Algebra.smul_def,map_sum,map_smul,smul_eq_mul]
  simpa only [he] using eq

def copies (K : Type) [Field K] [Algebra F K] (A : ι → σ → F) (h : ι)
    (z : Fin 5 × σ) : K := algebraMap F K (A h z.2)

theorem copies_rigid {A : ι → σ → F} (exact1 : ExactAt A t 1) (ht : 1 ≤ t)
    (B : Module.Basis (Fin r) F K) (four : (4:K) ≠ 0) : Rigid (copies K A) := by
  intro c zero
  let p := together (copies K A) c
  have step (i j k l : Fin 5) (d : Apart i j k l) :
      ∀ h z, c (i,z) h + c (j,z) h + c (k,z) h + c (l,z) h = 0 := by
    apply ordinary_up exact1 ht B (fun h z => c (i,z) h + c (j,z) h + c (k,z) h + c (l,z) h)
    intro y
    have eq := blend_four y (fun z => p (i,z)) (fun z => p (j,z))
      (fun z => p (k,z)) (fun z => p (l,z)) (by
        intro a b e f
        apply zero
        obtain ⟨ij,ik,il,jk,jl,kl⟩ := d
        simp [Apart,ij,ik,il,jk,jl,kl])
    rw [← eq]
    apply Finset.sum_congr rfl
    intro h _
    simp only [blend,p,together,copies,mul_add,Finset.sum_add_distrib]
    ring
  funext u h
  obtain ⟨i,z⟩ := u
  have a := step 0 1 2 3 (by unfold Apart; decide) h z
  have b := step 0 1 2 4 (by unfold Apart; decide) h z
  have d := step 0 1 3 4 (by unfold Apart; decide) h z
  have e := step 0 2 3 4 (by unfold Apart; decide) h z
  have f := step 1 2 3 4 (by unfold Apart; decide) h z
  change c (i,z) h = 0
  apply mul_left_cancel₀ four
  rw [mul_zero]
  fin_cases i
  · change 4*c (0,z) h = 0
    linear_combination a + b + d + e - 3*f
  · change 4*c (1,z) h = 0
    linear_combination a + b + d + f - 3*e
  · change 4*c (2,z) h = 0
    linear_combination a + b + e + f - 3*d
  · change 4*c (3,z) h = 0
    linear_combination a + d + e + f - 3*b
  · change 4*c (4,z) h = 0
    linear_combination b + d + e + f - 3*a

end
end TernaryLWE.Extension.First
