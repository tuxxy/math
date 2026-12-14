import PairContract

/-! Quadratic multipliers in the complete five-slot test are
detected by the original degree-five witness. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable [Fintype σ] [DecidableEq σ]

omit [Fintype ι] in
lemma bil_small (c : Coeff σ ι F) (h : ι) :
    (fun x => bil c x x h) ∈ below 3 := by
  let v : σ → σ → F := fun i j => c i j h
  have eq : (fun x => bil c x x h) = ∑ i, axis (unitRow i) * axis (v i) := by
    funext x
    simp [bil,axis,form,v,unitRow,Pi.single_apply,Finset.sum_apply,mul_comm]
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  exact below_mul (by simpa using axis_pow (unitRow i : σ → F) 1)
    (by simpa using axis_pow (v i) 1) (by omega)

omit [Fintype ι] in
lemma recover_bil {c : Coeff σ ι F} (sym : ∀ i j, c i j = c j i)
    (two : (2:F) ≠ 0) (h : ι) (low : (fun x => bil c x x h) ∈ below 2)
    (i j : σ) : c i j h = 0 := by
  have z : diff (unitRow i) (diff (unitRow j) (fun x => bil c x x h)) = 0 := by
    simpa [below] using diff_below (unitRow i) (diff_below (unitRow j) low)
  have e := congrFun z 0
  simp only [diff_at,zero_add,Pi.zero_apply] at e
  have add (x y : σ → F) :
      bil c (x+y) (x+y) h = bil c x x h + bil c x y h + (bil c y x h + bil c y y h) := by
    simp only [bil,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
    abel
  rw [add,bil_sym sym (unitRow j) (unitRow i)] at e
  have eq : bil c (unitRow i) (unitRow j) h = c i j h := by
    simp [bil,unitRow,Pi.single_apply,ite_mul]
  have zero : bil c 0 0 h = 0 := by simp [bil]
  rw [eq,zero] at e
  apply mul_left_cancel₀ two
  linear_combination e

variable [DecidableEq ι] {t r : ℕ}

theorem ordinary_two {A : ι → σ → F} (ex : ExactAt A t 2) (ht : 2 ≤ t)
    (two : (2:F) ≠ 0) (ten : (10:F) ≠ 0) : FullPair A := by
  intro c sym zero i j
  let a := fun h x => bil c x x h
  have he : act (lead ∘ A) a = 0 := by
    funext y
    simpa [act_apply,a,lead_eq,linA,axis,form,Finset.sum_apply,mul_comm] using
      diagonal_five A sym zero ten y
  have ha := ex a (bil_small c) (by rw [he]; exact Submodule.zero_mem _)
  have small : Submodule.span F {u | Boundary A t 2 u} ≤
      Submodule.pi Set.univ (fun _ => below 2) := by
    apply Submodule.span_le.mpr
    intro v hv
    change Boundary _ _ _ _ at hv
    cases hv with
    | lower _ h => exact fun i _ => h i
    | pair _ _ u h =>
      have hz : u = 0 := by simpa [below] using h
      rw [hz]; simp
    | field _ u h =>
      have hz : u = 0 := by simpa [below, show 2+1-2*t = 0 by omega] using h
      rw [hz]; simp
  funext h
  exact recover_bil sym two h (small ha h (Set.mem_univ _)) i j

variable [Algebra F K]

omit [Fintype σ] [DecidableEq σ] [DecidableEq ι] in
theorem lift_pair {A : ι → σ → F} (full : FullPair A) (B : Module.Basis (Fin r) F K) :
    FullPair (fun h i => algebraMap F K (A h i)) := by
  intro c sym z i j
  funext h
  apply B.ext_elem
  intro u
  rw [Pi.zero_apply,map_zero,Finsupp.zero_apply]
  let d : Coeff σ ι F := fun i j h => B.coord u (c i j h)
  have ds (i j) : d i j = d j i := by simp [d,sym i j]
  have test (a i j k l) : quint A d a i j k l = 0 := by
    have e := congrArg (B.coord u) (z a i j k l)
    have step (x : K) (y : F) : B.coord u (x * algebraMap F K y) = B.coord u x * y := by
      rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    simpa only [quint,entry,map_add,map_zero,map_sum,← map_mul (algebraMap F K),step,d] using e
  exact congrFun (full d ds test i j) h

theorem seven_witness [Nonempty σ] {A : ι → σ → F} (ex : ExactThrough A t 5)
    (ht : 2 ≤ t) (two : (2:F) ≠ 0) (ten : (10:F) ≠ 0) (four : (4:K) ≠ 0)
    (B : Module.Basis (Fin r) F K) :
    Rigid2 (repeatCols 7 (fun h i => algebraMap F K (A h i))) := by
  apply seven_rigid
  · exact copies_rigid (ex 1 (by decide)) (by omega) B four
  exact lift_pair (ordinary_two (ex 2 (by decide)) ht two ten) B

end
end TernaryLWE.Extension.First
