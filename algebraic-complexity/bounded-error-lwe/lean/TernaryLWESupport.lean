import TernaryLWEMixed

/-! Block support and coordinate restriction on the base grid. -/
namespace TernaryLWE
open MvPolynomial
noncomputable section

variable {F σ ι β : Type} [Field F]
  {block : σ → β} {T S : Finset β} {p g : Fn σ F} {w : σ → F}

def Based (block : σ → β) (T : Finset β) (w : σ → F) : Prop :=
  ∀ j, block j ∉ T → w j = 0

def localFns (F : Type) [Field F] (block : σ → β) (T : Finset β) :
    Submodule F (Fn σ F) where
  carrier := {u | ∀ x y, (∀ j, block j ∈ T → x j = y j) → u x = u y}
  zero_mem' := by intros x y _; rfl
  add_mem' := by
    intro x y hx hy s t h
    exact congrArg₂ (· + ·) (hx s t h) (hy s t h)
  smul_mem' := by
    intro c x hx s t h
    exact congrArg (c • ·) (hx s t h)

theorem local_mono (st : S ⊆ T) : localFns F block S ≤ localFns F block T :=
  fun _ hp x y h => hp x y (fun j hj => h j (st hj))

theorem local_mul (hp : p ∈ localFns F block T) (hg : g ∈ localFns F block T) :
    p*g ∈ localFns F block T :=
  fun x y h => congrArg₂ (· * ·) (hp x y h) (hg x y h)

theorem local_diff (hp : p ∈ localFns F block T) (w : σ → F) :
    diff w p ∈ localFns F block T := by
  intro x y h
  rw [diff_at,diff_at,hp x y h,hp (x+w) (y+w) (fun j hj => by simp [h j hj])]

theorem local_vanish (hp : p ∈ localFns F block T) (hw : ∀ j, block j ∈ T → w j = 0) :
    diff w p = 0 := by
  ext x
  rw [diff_at,hp (x+w) x (fun j hj => by simp [hw j hj]), sub_self,Pi.zero_apply]

variable [DecidableEq β]

theorem local_lead [Fintype σ] (hw : Based block T w) : lead w ∈ localFns F block T := by
  intro x y h
  simp only [lead,values_at, map_pow,form,map_sum,map_mul,eval_C,eval_X]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : block j ∈ T
  · rw [h j hj]
  · simp [hw j hj]

def clip (block : σ → β) (T : Finset β) : Fn σ F →ₗ[F] Fn σ F where
  toFun p x := p (fun j => if block j ∈ T then x j else 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem clip_fix (hp : p ∈ localFns F block T) : clip block T p = p :=
  funext fun x => hp _ x (fun _ hj => ite_eq_left hj)

theorem clip_inter (hp : p ∈ localFns F block S) (T : Finset β) :
    clip block T p ∈ localFns F block (S ∩ T) := by
  intro x y h
  apply hp
  intro j hj
  by_cases ht : block j ∈ T
  · simp [ht,h j (Finset.mem_inter.mpr ⟨hj,ht⟩)]
  · simp [ht]

theorem local_monomial (m : σ →₀ ℕ) (c : F) (sub : m.support.image block ⊆ T) :
    values (monomial m c) ∈ localFns F block T := by
  intro x y h
  rw [values_at,values_at,eval_monomial,eval_monomial]
  apply congrArg (c * ·)
  apply Finset.prod_congr rfl
  intro j hj
  dsimp only
  rw [h j (sub (Finset.mem_image_of_mem block hj))]

theorem clip_miss (m : σ →₀ ℕ) (c : F) (ns : ¬m.support.image block ⊆ T) :
    clip block T (values (monomial m c)) = 0 := by
  obtain ⟨b,hb,out⟩ := Finset.not_subset.mp ns
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  ext x
  simp only [clip,LinearMap.coe_mk,AddHom.coe_mk,values_at,eval_monomial,Pi.zero_apply,
    Finsupp.prod]
  rw [Finset.prod_eq_zero hj (by simp [out,zero_pow (Finsupp.mem_support_iff.mp hj)]),mul_zero]

theorem clip_below {N : ℕ} (hp : p ∈ below N) (block : σ → β) (T : Finset β) :
    clip block T p ∈ below N := by
  rcases mem_below.mp hp with rfl | ⟨f,df,rfl⟩
  · simp
  rw [← support_sum_monomial_coeff f,map_sum,map_sum]
  apply Submodule.sum_mem
  intro m hm
  by_cases sub : m.support.image block ⊆ T
  · rw [clip_fix (local_monomial m _ sub)]
    exact below_values ((totalDegree_monomial_le _ _).trans_lt ((le_totalDegree hm).trans_lt df))
  · rw [clip_miss m _ sub]; exact Submodule.zero_mem _

variable [DecidableEq ι] {edge : ι → Finset β} {k : ℕ}

theorem insert_local (i : ι) (sub : edge i ⊆ T)
    (hp : p ∈ localFns F block T) (hd : p ∈ below (k+1)) :
    Pi.single i p ∈ blockSpace F block edge k T := by
  rcases mem_below.mp hd with rfl | ⟨f,df,rfl⟩
  · simp
  let L : Fn σ F →ₗ[F] (ι → Fn σ F) := LinearMap.single F (fun _ : ι => Fn σ F) i
  change L (values f) ∈ blockSpace F block edge k T
  rw [← clip_fix hp,← support_sum_monomial_coeff f,map_sum,map_sum,map_sum]
  apply Submodule.sum_mem
  intro m hm
  by_cases st : m.support.image block ⊆ T
  · rw [clip_fix (local_monomial m _ st)]
    exact Submodule.subset_span
      ⟨i,m,_,(le_totalDegree hm).trans (Nat.le_of_lt_succ df),Finset.union_subset sub st,rfl⟩
  · simp [clip_miss m _ st]

variable [Fintype σ] [Fintype ι] {A : ι → σ → F}

theorem local_image (based : ∀ i, Based block (edge i) (A i))
    {u : ι → Fn σ F} (hu : u ∈ blockSpace F block edge k S) :
    act (lead ∘ A) u ∈ localFns F block S ⊓ below (k+4) := by
  have inc : blockSpace F block edge k S ≤
      (localFns F block S ⊓ below (k+4)).comap (act (lead ∘ A)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,m,c,dm,sub,rfl⟩
    change act (lead ∘ A) (Pi.single i (values (monomial m c))) ∈ localFns F block S ⊓ below (k+4)
    rw [act_single,Function.comp_apply]
    obtain ⟨hs,hm⟩ := Finset.union_subset_iff.mp sub
    refine ⟨local_mul (local_monomial m c hm) (local_mono hs (local_lead (based i))),?_⟩
    rw [lead_eq]
    exact below_mul (below_values ((totalDegree_monomial_le _ _).trans_lt (Nat.lt_succ_of_le dm)))
      (axis_pow _ _) (by omega)
  exact inc hu

end
end TernaryLWE
