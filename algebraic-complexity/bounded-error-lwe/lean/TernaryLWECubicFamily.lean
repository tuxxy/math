import TernaryLWEExtGrid

/-! Polynomial families of actual cubic maps and boundary columns
in the fixed ground-grid filtration. -/
namespace TernaryLWE.Ext
open MvPolynomial
noncomputable section

variable (F : Type) {K σ ι : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype σ] [Fintype ι] [DecidableEq ι]
  {t k : ℕ}

def multSpace (F K σ ι : Type) [Field F] [Field K] [Algebra F K] (k : ℕ) : Submodule K (ι → Grid F σ K) :=
  Submodule.pi Set.univ (fun _ => level F (k+1))


omit [Fintype K] in
theorem cube_product {x : Grid F σ K} (a : σ → K) (hx : x ∈ level F (k+1-3)) :
    x * top F a ∈ level F (k+1) := by
  by_cases small : k+1 ≤ 3
  · have : x = 0 := by simpa [level,Nat.sub_eq_zero_of_le small] using hx
    simp [this]
  exact level_mul hx (ax_pow F _ _) (by omega)

omit [Fintype K] [Fintype ι] in
theorem bd_bounded (A : ι → σ → K) : cols F A t k ≤ multSpace F K σ ι k := by
  apply Submodule.span_le.mpr
  intro u hu
  change Col F _ _ _ _ at hu
  have one (j : ι) (x : Grid F σ K) (hx : x ∈ level F (k+1)) :
      Pi.single j x ∈ multSpace F K σ ι k := by
    intro i _
    by_cases h : i = j
    · simpa [h]
    simp [h]
  cases hu with
  | lower a h => exact fun i _ => level_mono (Nat.le_succ k) (h i)
  | pair i j u h =>
    exact Submodule.sub_mem _ (one i _ (cube_product F _ h)) (one j _ (cube_product F _ h))
  | field i x h =>
    apply one
    by_cases sm : k+1 ≤ 2*t
    · have : x = 0 := by simpa [level,Nat.sub_eq_zero_of_le sm] using h
      simp [this]
    exact level_mul h (ax_pow F _ _) (by omega)

omit [Fintype K] in
variable [Fintype F] [ExpChar K (Fintype.card F)] in
theorem bd_cycle (A : ι → σ → K) (hq : Fintype.card F = 2*t+3) :
    cols F A t k ≤ (level F (k+3)).comap (action F A) := by
  apply Submodule.span_le.mpr
  intro u hu
  change Col F _ _ _ _ at hu
  change action F A u ∈ level F (k+3)
  cases hu with
  | lower a h =>
    rw [action_apply]
    apply Submodule.sum_mem
    intro i _
    rw [top]
    exact level_mul (h i) (ax_pow F _ _) (by omega)
  | pair i j u h =>
    rw [map_sub,action_single,action_single,
      mul_right_comm,sub_self]
    exact Submodule.zero_mem _
  | field i x h =>
    rw [action_single]
    rw [mul_assoc,top,← pow_add,← hq,ax_wrap]
    have ha : ax F (fun j => A i j ^ Fintype.card F) ∈ level F 2 := by
      simpa using ax_pow F (fun j => A i j ^ Fintype.card F) 1
    exact level_mul h ha (by omega)

def array (x : ι × σ → K) (i : ι) (j : σ) := x (i,j)

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
variable [Fintype F] in
theorem powers_family (i : ι) (d r : ℕ) (hr : r ≤ d) :
    (fun x : ι × σ → K => ax F (array x i) ^ r) ∈ families K (ι × σ) (Grid F σ K) d := by
  classical
  apply family_pi
  intro z
  apply scalar_as_family
  let L : MvPolynomial (ι × σ) K := ∑ j, X (i,j) * C (algebraMap F K (z j))
  have hl : L.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    exact fun j _ => (totalDegree_mul _ _).trans (by simp)
  refine ⟨L^r,(totalDegree_pow _ _).trans ((Nat.mul_le_mul_left r hl).trans (by omega)),?_⟩
  intro x
  simp [L,array,ax,form]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
variable [Fintype F] in
theorem lead_family (i : ι) (t : ℕ) :
    (fun x : ι × σ → K => top F (array x i)) ∈ families K (ι × σ) (Grid F σ K) (2*t+3) := by
  simp only [top]
  exact powers_family F _ _ _ (by omega)

def motions (F K σ ι : Type) [Field F] [Field K] [Algebra F K] [Fintype σ] [DecidableEq ι] (t k : ℕ) :
    Submodule K ((ι × σ → K) → ι → Grid F σ K) where
  carrier := {u | u ∈ families K (ι × σ) (ι → Grid F σ K) (2*t+3) ∧
    ∀ x, u x ∈ cols F (array x) t k}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ => Submodule.zero_mem _⟩
  add_mem' := fun h g => ⟨Submodule.add_mem _ h.1 g.1,
    fun x => Submodule.add_mem _ (h.2 x) (g.2 x)⟩
  smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1,
    fun x => Submodule.smul_mem _ c (h.2 x)⟩

omit [Fintype K] [Fintype ι] in
variable [Fintype F] in
theorem bd_motion (x : ι × σ → K) {a : ι → Grid F σ K} (h : a ∈ cols F (array x) t k) :
    ∃ z : motions F K σ ι t k, z.val x = a := by
  let L (i : ι) := LinearMap.single K (fun _ : ι => Grid F σ K) i
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h
  · intro u hu
    change Col F _ _ _ _ at hu
    cases hu with
    | lower u low =>
      exact ⟨⟨fun _ => u,family_const _,fun _ => Submodule.subset_span (Col.lower _ low)⟩,rfl⟩
    | pair i j u du =>
      let move : (ι × σ → K) → ι → Grid F σ K := fun y =>
        Pi.single i (u * top F (array y j)) - Pi.single j (u * top F (array y i))
      refine ⟨⟨move,?_,fun _ => Submodule.subset_span (Col.pair _ _ _ du)⟩,rfl⟩
      exact Submodule.sub_mem _
        (family_map (lead_family F j t) ((L i).comp (LinearMap.mulLeft K u)))
        (family_map (lead_family F i t) ((L j).comp (LinearMap.mulLeft K u)))
    | field i u du =>
      let move : (ι × σ → K) → ι → Grid F σ K := fun y => Pi.single i (u * ax F (array y i) ^ (2*t))
      refine ⟨⟨move,?_,fun _ => Submodule.subset_span (Col.field _ _ du)⟩,rfl⟩
      exact family_map (powers_family F i (2*t+3) (2*t) (by omega)) ((L i).comp (LinearMap.mulLeft K u))
  · exact ⟨0,rfl⟩
  · rintro a b _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨v+w,rfl⟩
  · rintro c a _ ⟨v,rfl⟩
    exact ⟨c • v,rfl⟩

end
end TernaryLWE.Ext

