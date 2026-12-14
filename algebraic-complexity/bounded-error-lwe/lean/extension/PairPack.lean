import PairGuard

/-! Read any specified coefficient by keeping its two endpoints
outside the packed columns. The supports of the packed columns are
disjoint and the endpoints are left as unit vectors. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

lemma downward [Nontrivial σ] {A : ι → σ → F} (ok : Rigid2 A) : Rigid A := by
  intro u hz
  have z (i j k l) (d : Apart i j k l) :
      entry A (u i) j k l + entry A (u j) i k l +
        entry A (u k) i j l + entry A (u l) i j k = 0 := by
    rw [← quad_entries]
    exact hz i j k l d
  funext i
  obtain ⟨j,ne⟩ := exists_ne i
  let t : σ → F := fun l => if l = j then 1 else 0
  let c : Coeff σ ι F := fun a b => t a • u b + t b • u a
  have sym (a b) : c a b = c b a := add_comm _ _
  have van : vanish5 A c := by
    intro a b d e f dis
    obtain ⟨ab,ad,ae,af,bd,be,bf,de,df,ef⟩ := dis
    have z₁ := z b d e f ⟨bd,be,bf,de,df,ef⟩
    have z₂ := z a d e f ⟨ad,ae,af,de,df,ef⟩
    have z₃ := z a b e f ⟨ab,ae,af,be,bf,ef⟩
    have z₄ := z a b d f ⟨ab,ad,af,bd,bf,df⟩
    have z₅ := z a b d e ⟨ab,ad,ae,bd,be,de⟩
    have eq (a b i j k) : entry A (c a b) i j k =
        t a * entry A (u b) i j k + t b * entry A (u a) i j k := by
      simp only [c,entry,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
        Finset.sum_add_distrib,Finset.mul_sum]
    simp only [quint,eq]
    linear_combination t a*z₁ + t b*z₂ + t d*z₃ + t e*z₄ + t f*z₅
  simpa [c,t,ne.symm] using ok c sym van j i ne

variable [Fintype σ] [DecidableEq σ]

def OnFive (A : ι → σ → F) (c : Coeff σ ι F) (U : Finset σ) :=
  ∀ a ∈ U, ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, ∀ l ∈ U,
    distinct5 a i j k l → quint A c a i j k l = 0

def separate (U : Finset σ) (w : τ → σ → F) :=
  (∀ i a, w i a ≠ 0 → a ∈ U) ∧ (∀ i j, i ≠ j → ∀ a, w i a ≠ 0 → w j a ≠ 0 → False)

lemma pack_five {A : ι → σ → F} {c : Coeff σ ι F} {U : Finset σ}
    (sym : ∀ i j, c i j = c j i) (onU : OnFive A c U)
    (w : τ → σ → F) (sep : separate U w) :
    vanish5 (fun h i => linA A h (w i)) (fun i j => bil c (w i) (w j)) := by
  intro a i j k l dis
  change quint (linA A) (bil c) (w a) (w i) (w j) (w k) (w l) = 0
  apply one_slot
  intro r hr
  rw [rotate5 _ (bil_sym sym)]
  apply one_slot
  intro s hs
  rw [rotate5 _ (bil_sym sym)]
  apply one_slot
  intro t ht
  rw [rotate5 _ (bil_sym sym)]
  apply one_slot
  intro u hu
  rw [rotate5 _ (bil_sym sym)]
  apply one_slot
  intro v hv
  have ne {i j : τ} {a b} (d : i ≠ j) (x : w i a ≠ 0) (y : w j b ≠ 0) : a ≠ b :=
    fun e => sep.2 i j d a x (e.symm ▸ y)
  obtain ⟨ai,aj,ak,al,ij,ik,il,jk,jl,kl⟩ := dis
  have eq := onU v (sep.1 _ _ hv) r (sep.1 _ _ hr) s (sep.1 _ _ hs) t (sep.1 _ _ ht)
    u (sep.1 _ _ hu) ⟨ne al.symm hv hr,ne il.symm hv hs,ne jl.symm hv ht,ne kl.symm hv hu,
    ne ai hr hs,ne aj hr ht,ne ak hr hu,ne ij hs ht,ne ik hs hu,ne jk ht hu⟩
  simpa [quint,entry,linA,bil,unitRow,Pi.single_apply,ite_mul] using eq


def twoMore (w : τ → σ → F) (a b : σ) : τ ⊕ Bool → σ → F :=
  Sum.elim w (fun z => if z then unitRow a else unitRow b)

omit [Fintype σ] in
lemma sep_more {U : Finset σ} {a b : σ} (ha : a ∈ U) (hb : b ∈ U) (ab : a ≠ b)
    (w : τ → σ → F) (sep : separate U w)
    (away : ∀ i, w i a = 0 ∧ w i b = 0) : separate U (twoMore w a b) := by
    constructor
    · rintro (i|(_|_)) u h
      · exact sep.1 i u h
      · have : u = b := by by_contra ne; simp [twoMore,unitRow,ne] at h
        exact this.symm ▸ hb
      have : u = a := by by_contra ne; simp [twoMore,unitRow,ne] at h
      exact this.symm ▸ ha
    rintro (i|(_|_)) (j|(_|_)) d u h g
    · exact sep.2 i j (fun e => d (congrArg Sum.inl e)) u h g
    all_goals
      simp [twoMore,unitRow,Pi.single_apply] at h g d
    all_goals
      subst u
      first | exact h (away _).1 | exact h (away _).2 | exact g (away _).1 | exact g (away _).2 | exact ab g | exact ab g.symm

omit [Fintype σ] [DecidableEq σ] in
lemma core_read [Nontrivial τ] (A : ι → τ ⊕ Bool → F) (c : Coeff (τ ⊕ Bool) ι F)
    (sym : ∀ i j, c i j = c j i) (z : vanish5 A c)
    (rig : Rigid2 (fun h i => A h (Sum.inl i))) : c (.inr true) (.inr false) = 0 := by
  let e : τ ↪ τ ⊕ Bool := ⟨Sum.inl,Sum.inl_injective⟩
  let B := fun h i => A h (e i)
  have inside := rig (fun i j => c (e i) (e j)) (fun _ _ => sym _ _)
    (restrict5 (e:=e) z (B:=B) (fun _ _ => rfl))
  exact endpoints (e:=e) (a:=Sum.inr true) (b:=Sum.inr false) (B:=B)
    z (fun _ _ => rfl) (downward rig) inside (by simp [e]) (by simp [e]) (by simp)

lemma read_pair [Nontrivial τ] {A : ι → σ → F} {c : Coeff σ ι F} {U : Finset σ}
    (sym : ∀ i j, c i j = c j i) (onU : OnFive A c U)
    {a b : σ} (ha : a ∈ U) (hb : b ∈ U) (ab : a ≠ b)
    (w : τ → σ → F) (sep : separate U w)
    (away : ∀ i, w i a = 0 ∧ w i b = 0)
    (rig : Rigid2 (fun h i => linA A h (w i))) : c a b = 0 := by
  let y := twoMore w a b
  have ss := sep_more ha hb ab w sep away
  have z := pack_five sym onU y ss
  have eq := core_read _ _ (fun _ _ => bil_sym sym _ _) z rig
  have ee : y (Sum.inr true) = unitRow a := rfl
  have ff : y (Sum.inr false) = unitRow b := rfl
  change bil c (y (Sum.inr true)) (y (Sum.inr false)) = 0 at eq
  rw [ee,ff] at eq
  funext h
  simpa [bil,unitRow,Pi.single_apply,ite_mul] using congrFun eq h

end
end TernaryLWE.Extension.First
