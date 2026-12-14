import SevenCopies

/-! Extend each of the five slots by linearity. On the diagonal this
is ten times the ordinary homogeneous quadratic multiplier relation. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable [Fintype σ] [DecidableEq σ]

def linA (A : ι → σ → F) (h : ι) (x : σ → F) := ∑ i, x i * A h i

def bil (c : Coeff σ ι F) (x y : σ → F) (h : ι) := ∑ i, x i * ∑ j, y j * c i j h

omit [DecidableEq σ] [Fintype ι] in
lemma bil_sym {c : Coeff σ ι F} (sym : ∀ i j, c i j = c j i) (x y : σ → F) :
    bil c x y = bil c y x := by
  funext h
  simp only [bil,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [sym i j]
  ring

omit [Fintype σ] [DecidableEq σ] in
lemma rotate5 (A : ι → σ → F) {c : Coeff σ ι F} (sym : ∀ i j, c i j = c j i)
    (a i j k l : σ) : quint A c a i j k l = quint A c i j k l a := by
  simp only [quint,sym i a,sym j a,sym k a,sym l a,entry,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  ring

lemma one_slot (A : ι → σ → F) (c : Coeff σ ι F) (a i j k l : σ → F)
    (z : ∀ u, a u ≠ 0 → quint (linA A) (bil c) (unitRow u) i j k l = 0) :
    quint (linA A) (bil c) a i j k l = 0 := by
  have eq : quint (linA A) (bil c) a i j k l =
      ∑ u, a u * quint (linA A) (bil c) (unitRow u) i j k l := by
    simp only [quint,entry,← Finset.sum_add_distrib]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun u h => a u * _)]
    apply Finset.sum_congr rfl
    intro h _
    have lu (u) : linA A h (unitRow u) = A h u := by simp [linA,unitRow,Pi.single_apply,ite_mul]
    let inner (u : σ) (y : σ → F) := ∑ j, y j * c u j h
    have bu (u) (y) : bil c (unitRow u) y h = inner u y := by
      simp [inner,bil,unitRow,Pi.single_apply,ite_mul]
    have la : linA A h a = ∑ u, a u * A h u := rfl
    have ba (y) : bil c a y h = ∑ u, a u * inner u y := rfl
    simp only [lu,bu,la,ba,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [eq]
  exact Finset.sum_eq_zero (fun u _ => by
    by_cases h : a u = 0
    · simp [h]
    rw [z u h,mul_zero])

theorem diagonal_five (A : ι → σ → F) {c : Coeff σ ι F} (sym : ∀ i j, c i j = c j i)
    (zero : ∀ a i j k l, quint A c a i j k l = 0) (ten : (10:F) ≠ 0) (x : σ → F) :
    ∑ h, bil c x x h * (linA A h x)^3 = 0 := by
  have z : quint (linA A) (bil c) x x x x x = 0 := by
    apply one_slot
    intro a _
    rw [rotate5 _ (bil_sym sym)]
    apply one_slot
    intro i _
    rw [rotate5 _ (bil_sym sym)]
    apply one_slot
    intro j _
    rw [rotate5 _ (bil_sym sym)]
    apply one_slot
    intro k _
    rw [rotate5 _ (bil_sym sym)]
    apply one_slot
    intro l _
    simpa [quint,entry,linA,bil,unitRow,Pi.single_apply,ite_mul] using zero l a i j k
  apply mul_left_cancel₀ ten
  rw [mul_zero,← z]
  simp only [quint,entry,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  ring

end
end TernaryLWE.Extension.First
