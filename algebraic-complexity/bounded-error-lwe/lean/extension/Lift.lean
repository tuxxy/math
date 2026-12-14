import TopScale

/-! A shifted pair of input factors commutes on every face.
Its highest multiplier part therefore replays at a smaller order.
Restriction to live shifts commutes with this argument. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

variable [DecidableEq ι]

def value (A : ι → σ → F) (b : ι → F) (x : σ → F) (i : ι) :=
  onFaces x (sample (A i) (b i))

def coeffs (A : ι → σ → F) (b : ι → F) (x : σ → F) (W : Finset σ) (i j : ι) :
    Table σ ι F := fun T => mob (gate W (value A b x i)) T • unitRow j

lemma coeff_value (A : ι → σ → F) (b : ι → F) (x : σ → F) (W : Finset σ) (i j : ι)
    (U : Finset σ) :
    render A b x (coeffs A b x W i j) U = gate W (value A b x i) U * value A b x j U := by
  let f := gate W (value A b x i)
  have e := congrFun (expand_mob f) U
  rw [Finset.sum_apply] at e
  change (∑ T, col A b x T (coeffs A b x W i j T)) U = f U * _
  rw [Finset.sum_apply,← e,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T _
  rw [col_eval]
  by_cases sub : T ⊆ U
  · simp [sub,f,coeffs,unitRow,Pi.single_apply,ite_mul,mul_ite,value,onFaces]
  simp [sub]

def comm (A : ι → σ → F) (b : ι → F) (x : σ → F) (W : Finset σ) (i j : ι) :=
  coeffs A b x W i j - coeffs A b x W j i

lemma comm_zero (A : ι → σ → F) (b : ι → F) (x : σ → F) (W : Finset σ) (i j : ι) :
    render A b x (comm A b x W i j) = 0 := by
  rw [comm,map_sub,sub_eq_zero]
  funext U
  rw [coeff_value,coeff_value]
  by_cases inc : W ⊆ U <;> simp [gate,inc,mul_comm]

omit [Fintype ι] in
lemma coeff_small {W : Finset σ} (i j : ι) (h : W.card+3 < T.card) :
    coeffs A b x W i j T = 0 := by
  have z : alt T (gate W (value A b x i)) = 0 := by
    apply alt_vanish
    intro u hu eq
    have := (support_card _ hu).trans (sample_degree _ _)
    have := Finset.card_union_le W u.support
    rw [eq] at this
    omega
  simp [coeffs,mob,z]

def top (L : Finset σ → Prop) (d : ℕ) (c : Table σ ι F) : Table σ ι F :=
  fun T => if L T ∧ T.card = d then c T else 0

omit [DecidableEq ι] in
lemma cut (th : Thick L s B) {c : Table σ ι F} (z : render A b x c = 0)
    (short : ∀ T, d < T.card → c T = 0) : Rep L A b x d (render A b x (top L d c)) := by
  let r : Table σ ι F := fun T => if L T ∧ T.card < d then -c T else 0
  refine ⟨r,?_,?_⟩
  · intro T ne
    exact Classical.byContradiction (fun h => ne (by simp [r,h]))
  intro U live
  have eq : render A b x (top L d c - r) U = render A b x c U := by
    change (∑ T, col A b x T ((top L d c - r) T)) U = (∑ T, col A b x T (c T)) U
    rw [Finset.sum_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro T _
    by_cases sub : T ⊆ U
    · have lt := th.down sub live
      rcases lt_trichotomy T.card d with low|same|big
      · simp [top,r,lt,low,low.ne]
      · simp [top,r,lt,same]
      simp [top,r,short T big]
    simp [col_eval,sub]
  rwa [map_sub,z,Pi.sub_apply,Pi.zero_apply,sub_eq_zero] at eq

def generator (L : Finset σ → Prop) (A : ι → σ → F) (W : Finset σ) (i j : ι) :=
  top L (W.card+3) (comm A 0 1 W i j)

lemma lift_generator (th : Thick L s B) (W : Finset σ) (i j : ι) :
    Rep L A b x (W.card+3) (render A b x (scale x (generator L A W i j))) := by
  have short (T) (h : W.card+3 < T.card) : comm A b x W i j T = 0 := by
    simp [comm,coeff_small i j h,coeff_small j i h]
  have low := cut th (comm_zero A b x W i j) short
  have eq : scale x (generator L A W i j) =
      weight x W • top L (W.card+3) (comm A b x W i j) := by
    funext V
    by_cases ok : L V ∧ V.card = W.card+3
    · have e (i j) : weight x V • coeffs A 0 1 W i j V =
          weight x W • coeffs A b x W i j V := by
        simp only [coeffs,mob,value,smul_smul,Pi.zero_apply]
        rw [mul_left_comm,← alt_scale ok.2 (A i) x (b i),mul_left_comm]
      change weight x V • top L (W.card+3) (comm A 0 1 W i j) V = weight x W • top L (W.card+3) (comm A b x W i j) V
      simp only [top,ok,and_self,ite_true,comm,Pi.sub_apply,smul_sub,e]
    simp [scale,generator,top,ok]
  rw [eq,map_smul]
  exact low.smul _

end
end TernaryLWE.Extension.Homogeneous
