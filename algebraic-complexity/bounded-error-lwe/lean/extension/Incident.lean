import ThinDetects

/-! If there are few visible six-sets, every nonzero pairing
has an endpoint in a triple of large incidence. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}


def crowded (E : Family σ) (t : ℕ) :=
  Finset.univ.filter (fun T => T.card = 3 ∧ t ≤ loads E T)

def mates (E : Family σ) (T : Finset σ) :=
  (E.filter (fun W => T ⊆ W)).image (fun W => W \ T)

omit [Fintype σ] in
lemma mates_bound (E : Family σ) (T : Finset σ) :
    (mates E T).card ≤ loads E T := Finset.card_image_le

lemma crowded_bound (E : Family σ) (all : ∀ W ∈ E, W.card = 6) (t : ℕ) :
    (crowded E t).card * t ≤ E.card * 64 := by
  calc
    _ = ∑ _ ∈ crowded E t, t := by simp
    _ ≤ ∑ T ∈ crowded E t, loads E T := Finset.sum_le_sum (fun T h =>
      (Finset.mem_filter.mp h).2.2)
    _ ≤ ∑ T, loads E T := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := by
      unfold loads
      simp only [Finset.card_filter]
      rw [Finset.sum_comm,← smul_eq_mul,← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro W hw
      have eq : Finset.univ.filter (fun U : Finset σ => U ⊆ W) = W.powerset := by
        ext U; simp
      rw [Finset.sum_boole,eq,Finset.card_powerset,all _ hw,Nat.cast_id]
      decide

variable {c : Table σ ι F}

lemma mate_zero (ct : T.card = 3) (cu : U.card = 3) (d : Disjoint T U)
    (out : U ∉ mates (visible (fun _ => True) A c) T) :
    pairing (fun _ => True) A c T U = 0 := by
  by_contra nz
  have mem : T ∪ U ∈ visible (fun _ => True) A c :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_union_of_disjoint d,ct,cu]⟩,
      T,U,⟨trivial,ct,trivial,cu,d,trivial⟩,rfl,nz⟩
  apply out
  exact Finset.mem_image.mpr ⟨T ∪ U,Finset.mem_filter.mpr ⟨mem,Finset.subset_union_left⟩,
    by rw [Finset.union_comm,Finset.union_sdiff_right,Finset.sdiff_eq_self_of_disjoint d.symm]⟩

variable {n m q t u : ℕ} [Fact (Nat.Prime q)]

theorem incident_pair {A : Fin m → Fin n → ZMod q}
    {c : Table (Fin n) (Fin m) (ZMod q)} {T U : Finset (Fin n)}
    (six : (6:ZMod q) ≠ 0) (good : twoBlocks A) (hn : 32 ≤ n)
    (ct : T.card = 3) (cu : U.card = 3)
    (nz : pairing (fun _ => True) A c T U ≠ 0)
    (few : (crowded (visible (fun _ => True) A c) t).card + u ≤ cap n)
    (cost : m*t + u ≤ cap n) :
    T ∈ crowded (visible (fun _ => True) A c) u ∨
      U ∈ crowded (visible (fun _ => True) A c) u := by
  let E := visible (fun _ => True) A c
  by_contra! h
  have lo : loads E T < u := Nat.lt_of_not_ge (fun he =>
    h.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ct,he⟩))
  have hi : loads E U < u := Nat.lt_of_not_ge (fun he =>
    h.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cu,he⟩))
  obtain ⟨e,f,sep,le,lf⟩ := good
  let X := crowded E t ∪ mates E T
  have xa : X.card < cap n := (Finset.card_union_le _ _).trans_lt
    ((Nat.add_lt_add_left ((mates_bound E T).trans_lt lo) _).trans_le few)
  have span := resilient (L:=fun _ => True) (fun _ _ => trivial) six X xa e le T (by omega)
  obtain ⟨I,inside,sz,det⟩ := thin_detects span
  rw [Fintype.card_fin] at sz
  let D := I.biUnion (mates E)
  have size : D.card ≤ m*t := by
    refine le_trans (Finset.card_biUnion_le_card_mul I _ t ?_) (Nat.mul_le_mul_right _ sz)
    intro V hv
    obtain ⟨cv,_,_,ok⟩ := (Finset.mem_filter.mp (inside hv)).2
    exact (mates_bound E V).trans (le_of_not_ge (fun big =>
      ok (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cv,big⟩))))
  have small : (D ∪ mates E U).card < cap n := (Finset.card_union_le _ _).trans_lt
    ((Nat.add_lt_add_of_le_of_lt size ((mates_bound E U).trans_lt hi)).trans_le cost)
  have det' := resilient (L:=fun _ => True) (fun _ _ => trivial) six _ small f lf U (by omega)
  apply nz
  apply rectangle det det'
  · intro V hv
    obtain ⟨cv,_,d,out⟩ := (Finset.mem_filter.mp (inside hv)).2
    exact mate_zero ct cv d.symm (fun h => out (Finset.mem_union_right _ h))
  · intro W hw
    obtain ⟨cw,_,d,out⟩ := (Finset.mem_filter.mp hw).2
    rw [pairing,add_comm]
    exact mate_zero cu cw d.symm (fun h => out (Finset.mem_union_right _ h))
  intro V hv W hw
  obtain ⟨cv,ve,_,_⟩ := (Finset.mem_filter.mp (inside hv)).2
  obtain ⟨cw,wf,_,out⟩ := (Finset.mem_filter.mp hw).2
  have dis : Disjoint V W := by
    apply Finset.disjoint_left.mpr
    intro i iv iw
    obtain ⟨a,ea⟩ := ve _ iv
    obtain ⟨b,eb⟩ := wf _ iw
    exact sep a b (ea.trans eb.symm)
  rw [pairing,add_comm]
  exact mate_zero cv cw dis (fun h => out (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨V,hv,h⟩)))

end
end TernaryLWE.Extension.Homogeneous
