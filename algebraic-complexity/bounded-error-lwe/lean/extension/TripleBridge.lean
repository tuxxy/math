import Third

/-! Two families of triples that admit all cross tests and detect
all combinations transfer vanishing of individual pairings to a
specified pair of triples, even when that pair overlaps. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

variable {c : Table σ ι F}

def Detects (L : Finset σ → Prop) (A : ι → σ → F) (I : Family σ) :=
  ∀ v, (∀ T ∈ I, test L A v T = 0) → v = 0

def tested (L : Finset σ → Prop) (T U : Finset σ) :=
  L T ∧ T.card = 3 ∧ L U ∧ U.card = 3 ∧ Disjoint T U ∧ L (T ∪ U)

def Bridge (L : Finset σ → Prop) (A : ι → σ → F) (U V : Finset σ) :=
  ∃ I J, Detects L A I ∧ Detects L A J ∧ (∀ X ∈ I, tested L U X) ∧
    (∀ Y ∈ J, tested L Y V) ∧ ∀ X ∈ I, ∀ Y ∈ J, tested L Y X

lemma factor_on {I : Family σ} (det : Detects L A I) (c : Table σ ι F) :
    ∃ K : ι → ι → F, ∀ U, (∀ X ∈ I, pairing L A c U X = 0) →
      ∀ i, c U i = ∑ j, K i j * row L A U j := by
  let D : (ι → F) →ₗ[F] (↥I → F) :=
    { toFun := fun v X => test L A v X.val
      map_add' := by intro x y; ext; simp
      map_smul' := by intro r x; ext; simp }
  have ker : D.ker = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    exact det v (fun X hX => congrFun (LinearMap.mem_ker.mp hv) ⟨X,hX⟩)
  obtain ⟨G,inv⟩ := LinearMap.exists_leftInverse_of_injective D ker
  have undo (v : ι → F) : G (D v) = v := LinearMap.congr_fun inv v
  refine ⟨fun i j => -(G (fun X => c X.val j)) i,?_⟩
  intro U orth i
  have eq : D (c U) = ∑ j, (-row L A U j) • (fun X : ↥I => c X.val j) := by
    funext X
    change test L A (c U) X.val = _
    rw [eq_neg_of_add_eq_zero_left (orth X.val X.property)]
    change -(∑ j, c X.val j * row L A U j) = _
    simp [Finset.sum_apply,mul_comm]
  have h := congrFun (congrArg G eq) i
  rw [undo,map_sum,Finset.sum_apply] at h
  simpa [map_smul,mul_comm] using h

theorem cross_transfer (br : Bridge L A T U)
    (z : ∀ X Y, tested L X Y → pairing L A c X Y = 0) : pairing L A c T U = 0 := by
  obtain ⟨I,J,di,dj,left,right,cross⟩ := br
  obtain ⟨K,eq⟩ := factor_on di c
  let v := fun j => c U j + ∑ i, K i j * row L A U i
  have reduce (V) (orth : ∀ X ∈ I, pairing L A c V X = 0) :
      pairing L A c V U = test L A v V := by
    change (∑ i, c V i * row L A U i) + (∑ j, c U j * row L A V j) =
      ∑ j, v j * row L A V j
    simp only [eq V orth,v,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
    rw [Finset.sum_comm,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have zero : v = 0 := dj v (fun Y hY =>
    (reduce Y (fun X hX => z _ _ (cross X hX Y hY))).symm.trans (z _ _ (right Y hY)))
  rw [reduce T (fun X hX => z _ _ (left X hX)),zero,map_zero,Pi.zero_apply]

theorem tested_witness [DecidableEq ι] (th : Thick L s B) (six : (6:F) ≠ 0) (two : (2:F) ≠ 0)
    {r w : ℕ} (dist : Distance A r w) (pos : 0 < r)
    (room : 3*B*(Fintype.card σ)^2 < w) (big : 3 ≤ s)
    (bridge : ∀ U V, L U → U.card = 3 → L V → V.card = 3 → Bridge L A U V)
    (bad : Extra L A 3) :
    ∃ c : Table σ ι F, (∀ T, c T ≠ 0 → L T ∧ T.card = 3) ∧
      (∀ U, L U → U.card = 6 → alt U (render A 0 1 c) = 0) ∧
      ∃ U V, tested L U V ∧ pairing L A c U V ≠ 0 := by
  obtain ⟨c,layer,z,U,V,hu,su,hv,sv,nz⟩ := third_witness th six two dist pos room big bad
  refine ⟨c,layer,z,?_⟩
  by_contra! no
  exact nz (cross_transfer (bridge U V hu su hv sv) no)

end
end TernaryLWE.Extension.Homogeneous
