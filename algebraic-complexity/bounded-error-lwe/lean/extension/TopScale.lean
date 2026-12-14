import PairResult

/-! The leading map is conjugate by diagonal changes of basis to the
map with unit scales and zero offsets, on any surviving family. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

def weight (x : σ → F) (T : Finset σ) := ∏ i ∈ T, x i

def scale (x : σ → F) : Table σ ι F →ₗ[F] Table σ ι F where
  toFun c T := weight x T • c T
  map_add' c u := by ext; simp [mul_add]
  map_smul' t c := by ext; simp [mul_left_comm]

omit [Fintype σ] [Fintype ι] [DecidableEq σ] in
lemma weight_ne (hx : ∀ i, x i ≠ 0) (T : Finset σ) : weight x T ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)

lemma alt_scale (size : U.card = T.card + 3) (a x : σ → F) (b : F) :
    weight x T * alt U (gate T (onFaces x (sample a b))) =
    weight x U * alt U (gate T (onFaces 1 (sample a 0))) := by
  by_cases sub : T ⊆ U
  · have card : (U \ T).card = 3 := by rw [Finset.card_sdiff_of_subset sub,size]; omega
    obtain ⟨i,j,k,ij,ik,jk,eq⟩ := Finset.card_eq_three.mp card
    have away (u) (mem : u ∈ ({i,j,k} : Finset σ)) : u ∉ T :=
      (Finset.mem_sdiff.mp (eq.symm ▸ mem : u ∈ U \ T)).2
    have hi := away i (by simp)
    have hj := away j (by simp)
    have hk := away k (by simp)
    have e := Finset.sdiff_union_of_subset sub
    rw [eq,Finset.insert_union,Finset.insert_union,Finset.singleton_union] at e
    rw [← e,alt_shift _ _ _ hi hj hk ij ik jk,alt_shift _ _ _ hi hj hk ij ik jk]
    simp only [weight,Finset.prod_insert (by simp [ij,ik,hi] : i ∉ insert j (insert k T)),
      Finset.prod_insert (by simp [jk,hj] : j ∉ insert k T),Finset.prod_insert hk,Pi.one_apply]
    ring
  rw [alt_gate_miss sub,alt_gate_miss sub,mul_zero,mul_zero]

lemma top_normalize (A : ι → σ → F) (b : ι → F) (x : σ → F) (c : Table σ ι F)
    (layer : ∀ T, c T ≠ 0 → T.card = d) (size : U.card = d+3) :
    alt U (render A b x (scale x c)) = weight x U * alt U (render A 0 1 c) := by
  change alt U (∑ T, col A b x T (weight x T • c T)) = _ * alt U (∑ T, col A 0 1 T (c T))
  rw [map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases ne : c T = 0
  · simp [ne]
  rw [map_smul,map_smul,smul_eq_mul]
  simp only [col,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [mul_left_comm,alt_scale (by rw [layer _ ne,size]),mul_left_comm (c T h)]
  rfl

omit [DecidableEq σ] [Fintype σ] [Fintype ι] in
lemma alt_ext {f g : FaceFn σ F} (h : ∀ U, alt U f = alt U g) : f = g := by
  suffices z : ∀ U, (f-g) U = 0 from sub_eq_zero.mp (funext z)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have zero : alt U (f-g) = 0 := by rw [map_sub,h,sub_self]
    change (∑ V ∈ U.powerset, (-1:F)^V.card * (f-g) V) = 0 at zero
    rw [Finset.sum_eq_single_of_mem U (Finset.mem_powerset.mpr (Finset.Subset.refl _))] at zero
    · exact (mul_eq_zero.mp zero).resolve_left (by simp)
    intro V hv ne
    rw [ih V (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hv,ne⟩),mul_zero]

def mob (f : FaceFn σ F) (T : Finset σ) := (-1:F)^T.card * alt T f

omit [Fintype ι] in
lemma expand_mob (f : FaceFn σ F) :
    (∑ T, (fun U => if T ⊆ U then mob f T else 0)) = f := by
  apply alt_ext
  intro U
  rw [map_sum,Finset.sum_eq_single_of_mem U (Finset.mem_univ _)]
  · change alt U (gate U (fun _ => mob f U)) = _
    rw [alt_gate_self,mob,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  intro V _ ne
  exact alt_off ne _

end
end TernaryLWE.Extension.Homogeneous
