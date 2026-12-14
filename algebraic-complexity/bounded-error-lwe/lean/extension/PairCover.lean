import StarLaw

/-! Order two. A small vertex cover of the active pairs forces an
isolated star. Each centre meeting the complement has many leaves. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable {n m q C : ℕ} [Fact (Nat.Prime q)]
    {L : Finset (Fin n) → Prop} {A : Fin m → Fin n → ZMod q}
    {y : Fin m → ZMod q} {x : Fin n → ZMod q} {c : Table (Fin n) (Fin m) (ZMod q)}
    {B : Finset (Fin n)}

def PairHit (c : Table (Fin n) (Fin m) (ZMod q)) (B : Finset (Fin n)) :=
  ∀ V, c V ≠ 0 → ∃ z ∈ V, z ∈ B

lemma outside_pair (h : Fall L A y x 2 c) (sp : Spread (n/4) c)
    (small : B.card < n/4) : ∃ T, c T ≠ 0 ∧ ¬ T ⊆ B := by
  obtain ⟨T,nt⟩ := h.exists_nonzero
  by_cases sub : T ⊆ B
  · obtain ⟨V,nv,ne,avoid,_⟩ := sp T nt B sub small
    refine ⟨V,nv,fun inc => ne ?_⟩
    rw [Finset.inter_eq_left.mpr inc] at avoid
    exact Finset.eq_of_subset_of_card_le avoid (by rw [(h.layer _ nt).2,(h.layer _ nv).2])
  exact ⟨T,nt,sub⟩

lemma pair_at {V : Finset (Fin n)} {z : Fin n} (two : V.card = 2) (mem : z ∈ V) :
    ∃ i, i ≠ z ∧ V = insert i {z} := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp
    (show (V.erase z).card = 1 by rw [Finset.card_erase_of_mem mem,two])
  have ne : i ≠ z := (Finset.mem_erase.mp (show i ∈ V.erase z by rw [hi]; simp)).1
  have eq := Finset.insert_erase mem
  rw [hi,Finset.pair_comm] at eq
  exact ⟨i,ne,eq.symm⟩

theorem pair_cover (h : Fall L A y x 2 c) (sp : Spread (n/4) c)
    (hx : ∀ i, x i ≠ 0) (hn : 32 ≤ n) (hit : PairHit c B) (small : B.card ≤ n/16)
    (ok : ¬ BadStar C A) :
    ∃ z ∈ B, ∃ S, Disjoint B S ∧ Star c {z} S ∧ n/8 ≤ S.card ∧ ¬Covered C L {z} S := by
  obtain ⟨T,nt,out⟩ := outside_pair h sp (B:=B) (by omega)
  obtain ⟨z,tz,bz⟩ := hit T nt
  obtain ⟨i,_,rfl⟩ := pair_at (h.layer T nt).2 tz
  have nb : i ∉ B := fun hi => out (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr bz))
  let S := Finset.univ.filter (fun u => u ∉ B ∧ c (insert u {z}) ≠ 0)
  have dis : Disjoint B S := Finset.disjoint_left.mpr (fun u hu mem => (Finset.mem_filter.mp mem).2.1 hu)
  have star : Star c {z} S := by
    refine ⟨Disjoint.mono_left (Finset.singleton_subset_iff.mpr bz) dis,
      fun u hu => (Finset.mem_filter.mp hu).2.2,?_⟩
    intro V sub nv
    obtain ⟨u,vu,bu⟩ := hit V nv
    have eq := Finset.mem_singleton.mp
      ((Finset.mem_union.mp (sub vu)).resolve_right (Finset.disjoint_left.mp dis bu))
    exact Finset.singleton_subset_iff.mpr (eq ▸ vu)
  have many : n/8 ≤ S.card := by
    by_contra! few
    have inc : insert i {z} ⊆ B ∪ S := Finset.insert_subset
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nb,nt⟩))
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ bz))
    obtain ⟨V,nv,ne,avoid,_⟩ := sp _ nt (B ∪ S) inc
      (by have := Finset.card_union_le B S; omega)
    have only (u) (vu : u ∈ V) (bu : u ∈ B) : u = z := by
      have hh := avoid (Finset.mem_inter.mpr ⟨vu,Finset.mem_union_left _ bu⟩)
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hh).resolve_left (fun e => nb (e ▸ bu)))
    obtain ⟨u,vu,bu⟩ := hit V nv
    have vz : z ∈ V := only _ vu bu ▸ vu
    obtain ⟨v,diff,rfl⟩ := pair_at (h.layer V nv).2 vz
    have vs : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun bv => diff (only _ (Finset.mem_insert_self _ _) bv),nv⟩
    have sub : insert v {z} ⊆ B ∪ S := Finset.insert_subset (Finset.mem_union_right _ vs)
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ bz))
    rw [Finset.inter_eq_left.mpr sub] at avoid
    exact ne (Finset.eq_of_subset_of_card_le avoid (by rw [(h.layer _ nt).2,(h.layer _ nv).2]))
  exact ⟨z,bz,S,dis,star,many,fun cov => ok ⟨L,y,x,2,c,hx,h,{z},S,by simp,star,many,cov⟩⟩

end
end TernaryLWE.Extension.First
