import Tables

/-! A degree fall on surviving faces is a cancellation on the top
layer which cannot be represented using strictly smaller shifts. -/
namespace TernaryLWE.Extension
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]

structure Fall (L : Finset σ → Prop) (A : ι → σ → F) (b : ι → F) (x : σ → F)
    (d : ℕ) (c : Table σ ι F) : Prop where
  layer : ∀ T, c T ≠ 0 → L T ∧ T.card = d
  cancel : ∀ U, L U → U.card = d+3 → alt U (render A b x c) = 0
  essential : ¬Rep L A b x d (render A b x c)

variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {f g : FaceFn σ F} {p : MvPolynomial σ F}

lemma col_short (T U : Finset σ) (c : ι → F) (lt : T.card + 3 < U.card) :
    alt U (col A b x T c) = 0 := by
  change alt U (∑ h, c h • gate T (onFaces x (sample (A h) (b h)))) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,alt_vanish,smul_zero]
  intro j hj he
  have sm := (support_card _ hj).trans (sample_degree _ _)
  have := Finset.card_union_le T j.support
  rw [he] at this
  omega

lemma table_short {a : Table σ ι F} (h : Fits L d a)
    {U : Finset σ} (hu : U.card = d+3) : alt U (render A b x a) = 0 := by
  change alt U (∑ T, col A b x T (a T)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro T _
  by_cases z : a T = 0
  · rw [z,map_zero,map_zero]
  have := (h T z).2
  exact col_short T U _ (by omega)

lemma alt_congr (th : Thick L s B) (eq : ∀ U, L U → f U = g U) {U : Finset σ}
    (hu : L U) : alt U f = alt U g := by
  apply Finset.sum_congr rfl
  intro V hv
  rw [eq V (th.down (Finset.mem_powerset.mp hv) hu)]

lemma descend (th : Thick L s B) (none : ∀ c, ¬Fall L A b x d c)
    (h : Rep L A b x (d+1) f)
    (z : ∀ U, L U → U.card = d+3 → alt U f = 0) : Rep L A b x d f := by
  obtain ⟨c,hc,he⟩ := h
  let a : Table σ ι F := fun T => if T.card = d then c T else 0
  have top : ∀ T, a T ≠ 0 → L T ∧ T.card = d := by
    intro T ne
    by_cases h : T.card = d
    · exact ⟨(hc T (by simpa [a,h] using ne)).1,h⟩
    exact False.elim (ne (by simp [a,h]))
  have rem : Fits L d (c-a) := by
    intro T ne
    by_cases h : T.card = d
    · exact False.elim (ne (by simp [a,h]))
    obtain ⟨ok,sm⟩ := hc T (by simpa [a,h] using ne)
    exact ⟨ok,by omega⟩
  have zero : ∀ U, L U → U.card = d+3 → alt U (render A b x a) = 0 := by
    intro U hu size
    have e : alt U (render A b x c) = 0 := (alt_congr th he hu).symm.trans (z U hu size)
    have t := table_short (A:=A) (b:=b) (x:=x) rem size
    simpa [e] using t
  have lower : Rep L A b x d (render A b x a) := by
    by_contra fail
    exact none a ⟨top,zero,fail⟩
  have rest : Rep L A b x d (render A b x (c-a)) := ⟨_,rem,fun _ _ => rfl⟩
  apply (rest.add lower).change
  intro U hu
  rw [he U hu,map_sub,sub_add_cancel]

lemma end_descent (th : Thick L s B) (none : ∀ j, j < d → ∀ c, ¬Fall L A b x j c)
    (h : Rep L A b x d (onFaces x p)) (low : p.totalDegree ≤ 2) :
    ∀ U, L U → onFaces x p U = 0 := by
  induction d with
  | zero =>
    obtain ⟨c,hc,he⟩ := h
    have zero : c = 0 := by
      ext T i
      by_cases z : c T = 0
      · simp [z]
      exact False.elim ((Nat.not_lt_zero _) (hc T z).2)
    intro U hu
    rw [he U hu,zero,map_zero,Pi.zero_apply]
  | succ d ih =>
    apply ih (fun j hj => none j (by omega))
    apply descend th (none d (by omega)) h
    intro U _ hu
    apply alt_below
    intro a ha e
    have := (support_card p ha).trans low
    rw [e] at this
    omega

variable [Fintype F] [DecidableEq ι] [DecidableEq F]

theorem face_replay (th : Thick L (d+3) B)
    (none : ∀ j, j ≤ d → ∀ c, ¬Fall L A b x j c)
    {bank : List (MvPolynomial σ F)} (valid : Proof (system A b) bank p)
    (kill : ∀ U ∈ large (d+3) bank, ¬L U) : Rep L A b x (d+1) (onFaces x p) := by
  induction valid with
  | seed h => exact Rep.seed th (by omega) h
  | add _ _ il ir => rw [map_add]; exact il.add ir
  | smul a _ ih => rw [map_smul]; exact ih.smul a
  | @mul i u hu _ ih =>
    have step : Rep L A b x d (onFaces x u) := by
      apply descend th (none d le_rfl) ih
      intro U live size
      apply alt_below
      intro a ha eq
      apply kill U _ live
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨u,List.mem_toFinset.mpr hu,Finset.mem_image.mpr ⟨a,ha,eq⟩⟩,size.ge⟩
    apply (step.bumped th i).change
    intro U _
    change eval (base U x) (X i * u) = _
    rw [map_mul,eval_X]
    rfl

end
end TernaryLWE.Extension
