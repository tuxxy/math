import FiveSlots

/-! Seven copies convert the test with repeated coordinates to the
test restricted to five distinct positions. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

def FullPair (A : ι → σ → F) :=
  ∀ c : Coeff σ ι F, (∀ a b, c a b = c b a) →
    (∀ a i j k l, quint A c a i j k l = 0) → ∀ i j, c i j = 0

def repeatCols (r : ℕ) (A : ι → σ → F) (h : ι) (i : Fin r × σ) : F := A h i.2

lemma other_five {a b : Fin 7} (ab : a ≠ b) :
    ∃ e : Fin 5 ↪ Fin 7, (∀ i, a ≠ e i) ∧ (∀ i, b ≠ e i) ∧
      ∀ r, a ≠ r → b ≠ r → ∃ j, e j = r := by
  let S := (Finset.univ : Finset (Fin 7)) \ {a,b}
  have eq : Fintype.card ↥S = 5 := by
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [ab]
  let e := (Fintype.equivFinOfCardEq eq).symm
  have ok (j) : a ≠ (e j).val ∧ b ≠ (e j).val := by
    have ne := (Finset.mem_sdiff.mp (e j).property).2
    exact ⟨fun h => ne (by simp [h]),fun h => ne (by simp [h])⟩
  refine ⟨⟨fun j => (e j).val,fun _ _ h => e.injective (Subtype.ext h)⟩,
    fun j => (ok j).1,fun j => (ok j).2,?_⟩
  intro r ar br
  let u : ↥S := ⟨r,by simp [S,ar.symm,br.symm]⟩
  exact ⟨e.symm u,congrArg Subtype.val (e.apply_symm_apply u)⟩

def expand (σ : Type) (e : Fin 5 ↪ Fin 7) : Fin 5 × σ ↪ Fin 7 × σ :=
  ⟨fun p => (e p.1,p.2),fun _ _ h =>
    Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (@Prod.snd (Fin 7) σ) h)⟩

variable {A : ι → σ → F} {c : Coeff (Fin 7 × σ) ι F}

lemma replace_copy (rig : Rigid (repeatCols 5 A)) (v : vanish5 (repeatCols 7 A) c)
    {a b r : Fin 7} (ar : a ≠ r) (br : b ≠ r) (i j : σ) : c (a,i) (r,j) = c (b,i) (r,j) := by
  by_cases eq : a = b
  · rw [eq]
  obtain ⟨e,da,db,all⟩ := other_five eq
  obtain ⟨s,rfl⟩ := all r ar br
  exact twin (e:=expand σ e) v (fun _ _ => rfl) rig
    (a:=(a,i)) (b:=(b,i)) (fun _ h => da _ (congrArg Prod.fst h))
    (fun _ h => db _ (congrArg Prod.fst h)) (fun _ => rfl) (s,j)

lemma cross_equal (rig : Rigid (repeatCols 5 A)) (sym : ∀ a b, c a b = c b a)
    (v : vanish5 (repeatCols 7 A) c) {a b : Fin 7} (ab : a ≠ b) (i j : σ) :
    c (a,i) (b,j) = c (0,i) (1,j) := by
  obtain ⟨r,ra,r0⟩ : ∃ r : Fin 7, r ≠ a ∧ r ≠ 0 := by
    by_cases h : a = 0
    · exact ⟨1,by rw [h]; decide,by decide⟩
    obtain ⟨f,h₁,h₂,_⟩ := other_five h
    exact ⟨f 0,(h₁ 0).symm,(h₂ 0).symm⟩
  rw [sym,replace_copy rig v ab.symm ra,sym (r,j),replace_copy rig v ra.symm r0.symm,
    sym (0,i),replace_copy rig v r0 (by decide : (1:Fin 7) ≠ 0),sym (1,j)]

theorem seven_rigid [Nonempty σ] (rig : Rigid (repeatCols 5 A)) (full : FullPair A) :
    Rigid2 (repeatCols 7 A) := by
  intro c sym v
  let d : Coeff σ ι F := fun i j => c (0,i) (1,j)
  have ds (i j) : d i j = d j i :=
    (sym _ _).trans (cross_equal rig sym v (by decide : (1:Fin 7) ≠ 0) j i)
  have zero : ∀ i j, d i j = 0 := by
    apply full d ds
    intro a i j k l
    have u := v (0,a) (1,i) (2,j) (3,k) (4,l) (by simp [distinct5,Apart])
    simp only [quint] at u
    rw [cross_equal rig sym v (by decide : (0:Fin 7) ≠ 2),
      cross_equal rig sym v (by decide : (0:Fin 7) ≠ 3),
      cross_equal rig sym v (by decide : (0:Fin 7) ≠ 4),
      cross_equal rig sym v (by decide : (1:Fin 7) ≠ 2),
      cross_equal rig sym v (by decide : (1:Fin 7) ≠ 3),
      cross_equal rig sym v (by decide : (1:Fin 7) ≠ 4),
      cross_equal rig sym v (by decide : (2:Fin 7) ≠ 3),
      cross_equal rig sym v (by decide : (2:Fin 7) ≠ 4),
      cross_equal rig sym v (by decide : (3:Fin 7) ≠ 4)] at u
    exact u
  have off (a b : Fin 7) (h : a ≠ b) (i j : σ) : c (a,i) (b,j) = 0 :=
    (cross_equal rig sym v h i j).trans (zero i j)
  rintro ⟨a,i⟩ ⟨b,j⟩ ne
  by_cases eq : a = b
  · subst b
    obtain ⟨r,ar⟩ := exists_ne a
    obtain ⟨e,da,_,_⟩ := other_five ar.symm
    apply rigid_three rig
    rintro ⟨u,x⟩ ⟨v',y⟩ ⟨w,z⟩ uv uw vw
    -- For internal pairs choose three different copies of each tested base coordinate.
    have d0 := da 0
    have d1 := da 1
    have d2 := da 2
    have e01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    have e02 : e 0 ≠ e 2 := e.injective.ne (by decide)
    have e12 : e 1 ≠ e 2 := e.injective.ne (by decide)
    have h := v (a,i) (a,j) (e 0,x) (e 1,y) (e 2,z)
      ⟨ne,fun h => d0 (congrArg Prod.fst h),fun h => d1 (congrArg Prod.fst h),
        fun h => d2 (congrArg Prod.fst h),by simp [Apart,d0,d1,d2,e01,e02,e12]⟩
    simpa [quint,off _ _ d0,off _ _ d1,off _ _ d2,off _ _ e01,off _ _ e02,off _ _ e12,
      entry,repeatCols] using h
  exact off _ _ eq _ _

end
end TernaryLWE.Extension.First
