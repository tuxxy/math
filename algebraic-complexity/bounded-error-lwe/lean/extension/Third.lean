import Homology

/-! At order three, a cancellation outside the commutation space
forces an individual pair of triples to have a nonzero symmetric
pairing. The two triples need not be disjoint. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

def row (L : Finset σ → Prop) (A : ι → σ → F) (T : Finset σ) (i : ι) :=
  if L T ∧ T.card = 3 then mob (gate ∅ (value A 0 1 i)) T else 0

def test (L : Finset σ → Prop) (A : ι → σ → F) : (ι → F) →ₗ[F] FaceFn σ F where
  toFun c T := ∑ h, c h * row L A T h
  map_add' c u := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' t c := by ext; simp [Finset.mul_sum,mul_assoc]

lemma test_entry (c : ι → F) {i j k : σ} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (live : L {i,j,k}) :
    test L A c {i,j,k} = 6 * entry A c i j k := by
  change (∑ h, c h * row L A {i,j,k} h) = _
  rw [entry,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  have len : ({i,j,k} : Finset σ).card = 3 := by simp [ij,ik,jk]
  rw [row,ite_eq_left ⟨live,len⟩,mob,len,value,show ({i,j,k} : Finset σ) = insert i (insert j (insert k ∅)) from rfl,
    alt_shift _ _ _ (by simp : i ∉ (∅ : Finset σ)) (by simp) (by simp) ij ik jk]
  simp only [Finset.card_empty,pow_zero,Pi.one_apply]
  ring

lemma test_injective (th : Thick L s B) (six : (6:F) ≠ 0)
    {r w : ℕ} (dist : Distance A r w) (pos : 0 < r)
    (room : 3*B*(Fintype.card σ)^2 < w) (big : 3 ≤ s) :
    (test L A).ker = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  change c = 0
  by_contra nz
  obtain ⟨i,j,k,_,_,_,ij,ik,jk,val,live⟩ :=
    fresh_triple th dist room (th.pairs ∅ (by simp)) (by simpa) nz
      (S:=∅) (by simpa)
  have eq := congrFun (LinearMap.mem_ker.mp hc) {i,j,k}
  rw [test_entry c ij ik jk live,Pi.zero_apply] at eq
  exact mul_ne_zero six val eq

def pairing (L : Finset σ → Prop) (A : ι → σ → F) (c : Table σ ι F) (U V : Finset σ) :=
  test L A (c U) V + test L A (c V) U

variable [DecidableEq ι]

omit [Fintype ι] in
lemma gen_empty (i j : ι) (T : Finset σ) :
    generator L A ∅ i j T = row L A T i • unitRow j - row L A T j • unitRow i := by
  by_cases ok : L T ∧ T.card = 3
  · simp [generator,top,comm,coeffs,row,ok.1,ok.2]
  simp only [generator,top,Finset.card_empty,zero_add,ite_eq_right ok,row,zero_smul,sub_zero]

lemma skew_span {c : Table σ ι F} (two : (2:F) ≠ 0) (K : ι → ι → F)
    (skew : ∀ i j, K i j = -K j i)
    (eq : ∀ i T, c T i = ∑ j, K i j * row L A T j) : c ∈ boundaries L A 3 := by
  let v : Table σ ι F := ∑ i, ∑ j, K i j • generator L A ∅ j i
  have mem : v ∈ boundaries L A 3 := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨∅,by simp,j,i,rfl⟩
  have e : v = (2:F) • c := by
    funext T h
    simp only [v,Finset.sum_apply,Pi.smul_apply,gen_empty,Pi.sub_apply,smul_eq_mul,
      mul_sub,Finset.sum_sub_distrib,unitRow,Pi.single_apply,mul_ite,mul_one,mul_zero]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [eq h T]
    have neg : ∑ i, K i h * row L A T i = -∑ i, K h i * row L A T i := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [skew i h,neg_mul]
    rw [neg]
    ring
  rw [e] at mem
  simpa [inv_smul_smul₀ two] using (boundaries L A 3).smul_mem (2:F)⁻¹ mem

lemma paired (ker : (test L A).ker = ⊥) (two : (2:F) ≠ 0)
    {c : Table σ ι F} (zero : ∀ U V, pairing L A c U V = 0) : c ∈ boundaries L A 3 := by
  obtain ⟨G,inv⟩ := LinearMap.exists_leftInverse_of_injective (test L A) ker
  have undo (v : ι → F) : G (test L A v) = v := LinearMap.congr_fun inv v
  let K := fun i j => -(G (fun T => c T j)) i
  have eq (i T) : c T i = ∑ j, K i j * row L A T j := by
    have e : test L A (c T) = ∑ j, (-row L A T j) • (fun V => c V j) := by
      funext V
      have h := zero T V
      rw [pairing] at h
      rw [eq_neg_of_add_eq_zero_left h]
      change -(∑ j, c V j * row L A T j) = _
      simp [Finset.sum_apply,mul_comm]
    have hh := congrFun (congrArg G e) i
    rw [undo,map_sum,Finset.sum_apply] at hh
    simpa [K,map_smul,mul_comm] using hh
  apply skew_span two K _ eq
  intro i j
  have e : (fun T => c T j) = test L A (K j) := funext (eq j)
  unfold K at e ⊢
  rw [e,undo]

theorem third_witness (th : Thick L s B) (six : (6:F) ≠ 0) (two : (2:F) ≠ 0)
    {r w : ℕ} (dist : Distance A r w) (pos : 0 < r)
    (room : 3*B*(Fintype.card σ)^2 < w) (big : 3 ≤ s) (bad : Extra L A 3) :
    ∃ c : Table σ ι F, (∀ T, c T ≠ 0 → L T ∧ T.card = 3) ∧
      (∀ U, L U → U.card = 6 → alt U (render A 0 1 c) = 0) ∧
      ∃ U V, L U ∧ U.card = 3 ∧ L V ∧ V.card = 3 ∧ pairing L A c U V ≠ 0 := by
  obtain ⟨c,layer,z,out⟩ := bad
  refine ⟨c,layer,z,?_⟩
  by_contra! no
  apply out
  apply paired (test_injective th six dist pos room big) two
  have off (T) (miss : ¬ (L T ∧ T.card = 3)) (V) : pairing L A c T V = 0 := by
    have ct : c T = 0 := Classical.byContradiction (fun h => miss (layer _ h))
    rw [pairing,ct,map_zero,Pi.zero_apply,zero_add]
    change ∑ h, c V h * row L A T h = 0
    exact Finset.sum_eq_zero (fun h _ => by rw [row,ite_eq_right miss,mul_zero])
  intro U V
  by_cases hu : L U ∧ U.card = 3
  · by_cases hv : L V ∧ V.card = 3
    · exact no U V hu.1 hu.2 hv.1 hv.2
    rw [pairing,add_comm]
    exact off V hv U
  exact off U hu V

end
end TernaryLWE.Extension.Homogeneous
