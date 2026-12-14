import TernaryLWEMain
import LWEImports

/-!
# From spanning cubics to degree-four proofs

At a fixed right-hand side, every cubic reduces to degree two. We prove
completeness for linear targets by separating a missing target and splitting
each input into its three linear factors. The extra degree is exactly what
allows multiplication of the cubic correction during a split.
-/
namespace TernaryLWE.Four
open MvPolynomial SemaevLastFall
noncomputable section
variable {F σ ι : Type} [Field F]
local notation "P" => MvPolynomial σ F
local notation "Space" => Submodule F P

theorem separate {W : Space} {p : P} (h : p ∉ W) :
    ∃ ℓ : P →ₗ[F] F, ℓ p ≠ 0 ∧ ∀ u ∈ W, ℓ u = 0 := by
  obtain ⟨ℓ,ne,zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨ℓ,ne, fun u hu => ?_⟩
  have hh : ℓ u ∈ W.map ℓ := Submodule.mem_map_of_mem hu
  rwa [zero, Submodule.mem_bot] at hh

theorem cover_step (W : Space) (d : ℕ) (one : 1 ∈ W)
    (step : ∀ i (w : P), w.totalDegree ≤ d → X i * w ∈ W) :
    ∀ p : P, p.totalDegree ≤ d+1 → p ∈ W := by
  intro p hp
  rw [p.as_sum]
  apply W.sum_mem
  intro s hs
  have bound := (totalDegree_monomial_le s (p.coeff s)).trans ((le_totalDegree hs).trans hp)
  suffices ∀ z : σ →₀ ℕ, ∀ b : F, ((monomial z) b).totalDegree ≤ d+1 → monomial z b ∈ W from
    this s _ bound
  apply induction_on_monomial (motive := fun v : P => v.totalDegree ≤ d+1 → v ∈ W)
  · intro a _
    simpa [smul_eq_C_mul] using W.smul_mem a one
  · intro w i _ hw
    by_cases hz : w = 0
    · simp [hz]
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _), totalDegree_X] at hw
    rw [mul_comm]
    exact step i w (by omega)

theorem cover_mul (W : Space) (d : ℕ) (u : P) (hu : u ∈ W)
    (step : ∀ i (w : P), w.totalDegree ≤ d → u * (X i * w) ∈ W) :
    ∀ p : P, p.totalDegree ≤ d+1 → u*p ∈ W := by
  let V := W.comap (LinearMap.mulLeft F u)
  have one : 1 ∈ V := by
    change u * 1 ∈ W
    simpa
  exact cover_step V d one step

theorem cover_three (W : Space) (lo : restrictTotalDegree σ F 2 ≤ W)
    (hi : ∀ i j k, X i * (X j * X k) ∈ W) :
    ∀ p : P, p.totalDegree ≤ 3 → p ∈ W := by
  have small (p : P) (h : p.totalDegree ≤ 2) : p ∈ W :=
    lo ((mem_restrictTotalDegree _ _ _).mpr h)
  refine cover_step W 2 (small 1 (by simp)) ?_
  intro i
  refine cover_mul W 1 (X i) (small _ (by simp)) ?_
  intro j u hu
  rw [← mul_assoc]
  refine cover_mul W 0 (X i * X j) (small _ ((totalDegree_mul _ _).trans (by simp))) ?_ u hu
  intro k p hp
  rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)]
  have h := W.smul_mem (p.coeff 0) (hi i j k)
  rw [smul_eq_C_mul, mul_comm, mul_assoc, mul_assoc] at h
  rw [mul_assoc]
  exact h

/-- Closure for linear multipliers with a predecessor of degree at most three. -/
def Stable (W : Space) : Prop :=
  ∀ (t u : P), t.totalDegree ≤ 1 → u.totalDegree ≤ 3 → u ∈ W → t*u ∈ W

def Reduces (W : Space) : Prop :=
  ∀ u : P, u.totalDegree ≤ 3 → ∃ r : P, r.totalDegree ≤ 2 ∧ u-r ∈ W

theorem Reduces.mono {W V : Space} (h : Reduces W) (sub : W ≤ V) : Reduces V := by
  intro u hu
  obtain ⟨r,d,m⟩ := h u hu
  exact ⟨r,d,sub m⟩

def shift (W : Space) (t : P) : Space :=
  W ⊔ (restrictTotalDegree σ F 3 ⊓ W.comap (LinearMap.mulLeft F t))

theorem grow (W : Space) (t : P) : W ≤ shift W t := le_sup_left

theorem shifted {W : Space} {t u : P} (s : Stable W)
    (ht : t.totalDegree ≤ 1) (hu : u.totalDegree ≤ 3) :
    u ∈ shift W t ↔ t*u ∈ W := by
  constructor
  · intro h
    obtain ⟨v,hv,w,⟨hw,tw⟩,eq⟩ := Submodule.mem_sup.mp h
    have d := (mem_restrictTotalDegree _ _ _).mp hw
    have dv : v.totalDegree ≤ 3 := by
      rw [← add_sub_cancel_right v w, eq]
      exact (totalDegree_sub _ _).trans (max_le hu d)
    rw [← eq, mul_add]
    exact W.add_mem (s _ _ ht dv hv) tw
  · intro h
    exact le_sup_right (a := W) (b := restrictTotalDegree σ F 3 ⊓
      W.comap (LinearMap.mulLeft F t)) (show u ∈ _ from
        ⟨(mem_restrictTotalDegree _ _ _).mpr hu,h⟩)

theorem stable_shift {W : Space} {t : P} (s : Stable W) (r : Reduces W)
    (ht : t.totalDegree ≤ 1) : Stable (shift W t) := by
  intro a u ha hu mem
  obtain ⟨v,hv,hsub⟩ := r u hu
  have vu : v ∈ shift W t := by
    simpa using (shift W t).sub_mem mem (grow W t hsub)
  have dv : v.totalDegree ≤ 3 := by omega
  have tv := (shifted s ht dv).mp vu
  have av : a*v ∈ shift W t := by
    apply (shifted s ht ((totalDegree_mul a v).trans (by omega))).mpr
    rw [mul_left_comm]
    exact s _ _ ha ((totalDegree_mul _ _).trans (by omega)) tv
  have rest := s a (u-v) ha ((totalDegree_sub _ _).trans (by omega)) hsub
  rw [mul_sub] at rest
  simpa using (shift W t).add_mem (grow W t rest) av


theorem split_pair {W : Space} {p a b c : P}
    (s : Stable W) (r : Reduces W) (hp : p.totalDegree ≤ 1)
    (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) (hc : c.totalDegree ≤ 1)
    (rel : a*(b*c) ∈ W) (miss : a*(b*p) ∉ W) :
    ∃ V : Space, W ≤ V ∧ Stable V ∧ p ∉ V ∧ c ∈ V := by
  have sa := stable_shift s r ha
  have sb := stable_shift sa (r.mono (grow W a)) hb
  have transfer (f : P) (hf : f.totalDegree ≤ 1) :
      f ∈ shift (shift W a) b ↔ a*(b*f) ∈ W :=
    (shifted sa hb (by omega : f.totalDegree ≤ 3)).trans
      (shifted s ha ((totalDegree_mul b f).trans (by omega)))
  exact ⟨_,(grow W a).trans (grow _ b),sb,(transfer p hp).not.mpr miss,(transfer c hc).mpr rel⟩

/-- At least one of the three interpolation numerators still separates p. -/
theorem split_cube [DecidableEq F] {W : Space} {p t : P} (two : (2 : F) ≠ 0)
    (s : Stable W) (r : Reduces W) (hp : p.totalDegree ≤ 1)
    (ht : t.totalDegree ≤ 1) (rel : cube t ∈ W) (miss : p ∉ W) :
    ∃ V : Space, W ≤ V ∧ Stable V ∧ p ∉ V ∧ ∃ c : F, c ∈ ternary F ∧ t-C c ∈ V := by
  classical
  have plus : (t+1).totalDegree ≤ 1 := (totalDegree_add _ _).trans (by simp [ht])
  have minus : (t-1).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp [ht])
  by_cases a : (t+1)*((t-1)*p) ∈ W
  · by_cases b : t*((t+1)*p) ∈ W
    · have c : t*((t-1)*p) ∉ W := by
        intro h
        have h2 := W.sub_mem (W.add_mem b h) (W.add_mem a a)
        have eq : t*((t+1)*p) + t*((t-1)*p) -
            ((t+1)*((t-1)*p)+(t+1)*((t-1)*p)) = (2 : F) • p := by
          rw [smul_eq_C_mul, map_ofNat]
          ring
        rw [eq] at h2
        exact miss ((W.smul_mem_iff two).mp h2)
      obtain ⟨V,l,ss,n,m⟩ := split_pair s r hp ht minus plus
        (by rwa [show t*((t-1)*(t+1)) = cube t by unfold cube; ring]) c
      exact ⟨V,l,ss,n,-1,by simp [ternary],by simpa using m⟩
    obtain ⟨V,l,ss,n,m⟩ := split_pair s r hp ht plus minus
      (by rwa [show t*((t+1)*(t-1)) = cube t by unfold cube; ring]) b
    exact ⟨V,l,ss,n,1,by simp [ternary],by simpa using m⟩
  obtain ⟨V,l,ss,n,m⟩ := split_pair s r hp plus minus ht
    (by rwa [show (t+1)*((t-1)*t) = cube t by unfold cube; ring]) a
  exact ⟨V,l,ss,n,0,by simp [ternary],by simpa using m⟩


variable [Fintype σ] [DecidableEq F] {A : ι → σ → F} {b : ι → F}

theorem split_rows (two : (2 : F) ≠ 0) {W : Space} {p : P}
    (s : Stable W) (r : Reduces W) (hp : p.totalDegree ≤ 1) (miss : p ∉ W)
    (inputs : ∀ i, sample (A i) (b i) ∈ W) (T : Finset ι) :
    ∃ V : Space, W ≤ V ∧ Stable V ∧ p ∉ V ∧
      ∀ i ∈ T, ∃ c : F, c ∈ ternary F ∧ form (A i) - C (b i) - C c ∈ V := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨W,le_rfl,s,miss, by simp⟩
  | @insert i T _ ih =>
    obtain ⟨U,l,su,missu,h⟩ := ih
    have dt : (form (A i) - C (b i)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (form_degree _) (by simp))
    obtain ⟨V,l',sv,missv,m⟩ := split_cube two su (r.mono l) hp dt (l (inputs i)) missu
    refine ⟨V,l.trans l',sv,missv,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact m
    obtain ⟨c,hc,mj⟩ := h j hj
    exact ⟨c,hc,l' mj⟩

omit [Fintype σ] [DecidableEq F] in
theorem map_const (ℓ : P →ₗ[F] F) (x : F) : ℓ (C x) = x * ℓ 1 := by
  simpa only [smul_eq_C_mul, mul_one, smul_eq_mul] using ℓ.map_smul x (1 : P)

omit [DecidableEq F] in
theorem map_form (ℓ : P →ₗ[F] F) (a : σ → F) :
    ℓ (form a) = ∑ j, a j * ℓ (X j) := by
  unfold form
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

variable [Fintype ι] [Fintype F]

/-- A missing affine target produces a functional on constants and coordinates.
The collision condition excludes a nonzero vector at infinity. -/
theorem witness (two : (2 : F) ≠ 0) (clean : ¬Collision A)
    (r : Reduces (cappedSpace (system A b) 4))
    {p : P} (hp : p.totalDegree ≤ 1) (miss : p ∉ cappedSpace (system A b) 4)
    (test : ∀ ℓ : P →ₗ[F] F, ℓ p ≠ 0 → ℓ 1 = 0 → (fun j => ℓ (X j)) ≠ 0) :
    ∃ ℓ : P →ₗ[F] F, ℓ p ≠ 0 ∧ ℓ 1 ≠ 0 ∧ solves A b (fun j => ℓ (X j) / ℓ 1) := by
  have stable : Stable (cappedSpace (system A b) 4) :=
    fun t u ht hu m => mul_mem_cappedSpace m ((totalDegree_mul t u).trans (by omega))
  have seeds (i : ι) : sample (A i) (b i) ∈ cappedSpace (system A b) 4 :=
    mem_cappedSpace_of_input (Or.inl ⟨i,rfl⟩) ((sample_degree _ _).trans (by decide))
  obtain ⟨V,_,_,missv,h⟩ := split_rows (A := A) (b := b) two stable r hp miss seeds Finset.univ
  obtain ⟨ℓ,ne,zero⟩ := separate missv
  have row (i : ι) : ∃ c : F, c ∈ ternary F ∧
      (∑ j, A i j * ℓ (X j)) - b i * ℓ 1 - c * ℓ 1 = 0 := by
    obtain ⟨c,mc,hc⟩ := h i (Finset.mem_univ _)
    exact ⟨c,mc,by simpa only [map_sub,map_const,map_form] using zero _ hc⟩
  have nz : ℓ 1 ≠ 0 := by
    intro z
    apply clean
    refine ⟨_,test ℓ ne z,?_⟩
    intro i
    obtain ⟨c,_,e⟩ := row i
    simp only [z,mul_zero,sub_zero] at e
    unfold response
    rw [e]
    simp [differences]
  refine ⟨ℓ,ne,nz,(is_error _ _ _).mpr ?_⟩
  intro i
  obtain ⟨c,mc,e⟩ := row i
  have idn : b i - response A (fun j => ℓ (X j) / ℓ 1) i = -c := by
    simp only [response, ← mul_div_assoc, ← Finset.sum_div]
    field_simp
    linear_combination -e
  rw [idn]
  simp only [ternary, Finset.mem_insert, Finset.mem_singleton] at mc
  rcases mc with rfl|rfl|rfl <;> simp [ternary]

theorem refutation (two : (2 : F) ≠ 0) (clean : ¬Collision A)
    (r : Reduces (cappedSpace (system A b) 4)) (empty : ∀ x, ¬solves A b x) :
    1 ∈ cappedSpace (system A b) 4 := by
  by_contra miss
  obtain ⟨_,_,_,sol⟩ := witness two clean r (by simp) miss
    (fun _ ne h => (ne h).elim)
  exact empty _ sol

theorem coordinate (two : (2 : F) ≠ 0) (clean : ¬Collision A)
    (r : Reduces (cappedSpace (system A b) 4)) (x : σ → F)
    (unique : ∀ y, solves A b y → y = x) (j : σ) :
    X j - C (x j) ∈ cappedSpace (system A b) 4 := by
  by_contra miss
  have dp : (X j - C (x j)).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  have test (ℓ : P →ₗ[F] F) (ne : ℓ (X j - C (x j)) ≠ 0) (z : ℓ 1 = 0) :
      (fun i => ℓ (X i)) ≠ 0 := by
    intro h
    apply ne
    simp [map_const,z,show ℓ (X j) = 0 from congrFun h j]
  obtain ⟨ℓ,ne,nz,sol⟩ := witness two clean r dp miss test
  have eq : ℓ (X j) / ℓ 1 = x j := congrFun (unique _ sol) j
  exact ne (by rw [map_sub,map_const,(div_eq_iff nz).mp eq,sub_self])

end
end TernaryLWE.Four

