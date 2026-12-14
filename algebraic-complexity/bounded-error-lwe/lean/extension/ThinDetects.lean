import SixReduction

/-! A spanning family can be reduced to m triples. This controls the
cost of forbidding every nonzero cross pairing with that family. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}


lemma thin_detects {I : Family σ} (det : Detects L A I) :
    ∃ B ⊆ I, B.card ≤ Fintype.card ι ∧ Detects L A B := by
  let f := fun T : ↥I => row L A T.val
  obtain ⟨κ,e,inj,span,ind⟩ := exists_linearIndependent' F f
  let : Fintype κ := Fintype.ofInjective e inj
  let g := fun i => (e i).val
  have sm := ind.fintype_card_le_finrank
  rw [Module.finrank_pi] at sm
  refine ⟨Finset.univ.image g,?_,Finset.card_image_le.trans (Finset.card_univ.trans_le sm),?_⟩
  · intro T ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact (e i).property
  intro v hv
  apply det v
  intro X hx
  let r : (ι → F) →ₗ[F] F :=
    { toFun := fun u => ∑ i, v i * u i
      map_add' := by intro x y; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intro a y; simp [Finset.mul_sum,mul_left_comm] }
  have le : Submodule.span F (Set.range f) ≤ r.ker := by
    rw [← span]
    apply Submodule.span_le.mpr
    rintro u ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (hv _ (Finset.mem_image_of_mem g (Finset.mem_univ i)))
  exact LinearMap.mem_ker.mp (le (Submodule.subset_span (Set.mem_range_self (f:=f) ⟨X,hx⟩)))

theorem rectangle {I J : Family σ} {c : Table σ ι F}
    (di : Detects L A I) (dj : Detects L A J)
    (left : ∀ X ∈ I, pairing L A c T X = 0)
    (right : ∀ Y ∈ J, pairing L A c Y U = 0)
    (cross : ∀ X ∈ I, ∀ Y ∈ J, pairing L A c Y X = 0) :
    pairing L A c T U = 0 := by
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
    (reduce Y (fun X hX => cross X hX Y hY)).symm.trans (right Y hY))
  rw [reduce T (fun X hX => left X hX),zero,map_zero,Pi.zero_apply]

variable {n m q : ℕ} [Fact (Nat.Prime q)]

def available (G : Family (Fin n)) (e : Fin (n/2) ↪ Fin n)
    (T : Finset (Fin n)) :=
  Finset.univ.filter (fun W => W.card = 3 ∧ (∀ i ∈ W, i ∈ Set.range e) ∧
    Disjoint W T ∧ W ∉ G)

lemma resilient {A : Fin m → Fin n → ZMod q} {L : Finset (Fin n) → Prop}
    (all : ∀ W, W.card = 3 → L W) (six : (6:ZMod q) ≠ 0)
    (G : Family (Fin n)) (few : G.card < cap n)
    (e : Fin (n/2) ↪ Fin n) (good : TensorGood (part A e))
    (T : Finset (Fin n)) (small : T.card < n/2/4) : Detects L A (available G e T) := by
  intro c zero
  by_contra nz
  let S := Finset.univ.filter (fun i => e i ∈ T)
  have size : S.card ≤ T.card := Finset.card_le_card_of_injOn e
    (fun _ hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => e.injective h)
  let Y := triples (part A e) c S
  have large : cap n ≤ Y.card := good c nz S (size.trans_lt small)
  have inc : Y.image (Finset.map e) ⊆ G := by
    intro W hw
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk,rfl,val⟩ := from_triples hv
    rw [Finset.map_insert,Finset.map_insert,Finset.map_singleton]
    by_contra miss
    have card : ({e i,e j,e k} : Finset (Fin n)).card = 3 := by simp [ij,ik,jk]
    have out (u) (hu : u ∉ S) : e u ∉ T := fun h =>
      hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have mem : ({e i,e j,e k} : Finset (Fin n)) ∈ available G e T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,card,?_,?_,miss⟩
      · intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl|rfl <;> exact Set.mem_range_self _
      simp [Finset.disjoint_left,out _ hi,out _ hj,out _ hk]
    have eq := zero _ mem
    rw [test_entry c (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk) (all _ card)] at eq
    exact mul_ne_zero six val eq
  have bd := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ (Finset.map_injective e)] at bd
  exact few.not_ge (large.trans bd)

omit [Fintype ι] in

end
end TernaryLWE.Extension.Homogeneous
