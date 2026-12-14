import Descent

/-! Only multiplication predecessors have to be covered. Pruning
preserves the detection of every nonzero target of degree at most two. -/
namespace TernaryLWE.Extension
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {f g : FaceFn σ F} {p : MvPolynomial σ F}

variable {rows : List (MvPolynomial σ F)} {v : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem Paid.predecessors {I : Set (MvPolynomial σ F)} (h : Paid I rows v) :
    ∃ bank, size bank = v ∧ ∀ all, bank ⊆ all → ∀ u ∈ rows, Proof I all u := by
  induction h with
  | start => exact ⟨[],rfl,by simp⟩
  | input _ seed ih =>
    obtain ⟨bank,eq,old⟩ := ih
    refine ⟨bank,eq,?_⟩
    intro all sub p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact .seed seed
    exact old all sub p hp
  | combine _ hp hq a b ih =>
    obtain ⟨bank,eq,old⟩ := ih
    refine ⟨bank,eq,?_⟩
    intro all sub p h
    rcases List.mem_cons.mp h with rfl|h
    · exact .add (.smul a (old all sub _ hp)) (.smul b (old all sub _ hq))
    exact old all sub p h
  | @multiply rows p v _ hp i ih =>
    obtain ⟨bank,eq,old⟩ := ih
    refine ⟨p::bank,?_,?_⟩
    · rw [support_X_mul,Finset.card_map,← eq]
      rfl
    intro all sub z hz
    have prev := old all (fun _ hm => sub (List.mem_cons_of_mem _ hm))
    rcases List.mem_cons.mp hz with rfl|hz
    · exact Derivable.mul i (sub (List.mem_cons_self ..)) (prev _ hp)
    exact prev z hz

variable [DecidableEq F] [Fintype F] [DecidableEq ι]

theorem short_fall (three : (ternary F).card = 3)
    (valid : Paid (system A b) rows v) (mem : p ∈ rows) (ne : p ≠ 0)
    (low : p.totalDegree ≤ 2) {R : ℕ} (pos : 0 < R) (small : v < R^(d+1)) :
    ∃ (H : Family σ), H.card ≤ v ∧ (∀ U ∈ H, U.card = d+3) ∧
      Thick (survives H (d+3) R) (d+3) (2^(d+3)*((d+3)*R)) ∧
      ∃ (x : σ → F), (∀ i, x i ≠ 0) ∧ ∃ j ≤ d, ∃ c, Fall (survives H (d+3) R) A b x j c := by
  obtain ⟨bank,hb,old⟩ := valid.predecessors
  obtain ⟨H,le,all,hit⟩ := marks (large (d+3) bank) (d+3)
  have bd := le.trans ((large_le_size (d+3) bank).trans_eq hb)
  have th := thick_survives all pos (by
    rw [show d+3-2 = d+1 by omega]; exact bd.trans_lt small)
  obtain ⟨x,hx,U,hu,hp⟩ := detect_low three ne low
  refine ⟨H,bd,all,th,x,hx,?_⟩
  by_contra! none
  have rep := face_replay th none (old bank (fun _ h => h) p mem) (by
    intro T ht
    obtain ⟨V,hv,sub⟩ := hit T ht (Finset.mem_filter.mp ht).2
    exact forbidden R _ hv (all V hv) sub)
  exact hp (end_descent th (fun j hj => none j (by omega)) rep low U (th.pairs _ hu))

omit [Fintype F] [DecidableEq ι] in
lemma Fall.exists_nonzero {c : Table σ ι F} (h : Fall L A b x d c) : ∃ T, c T ≠ 0 := by
  by_contra! z
  apply h.essential
  have eq : c = 0 := funext z
  rw [eq,map_zero]
  exact rep_zero

end
end TernaryLWE.Extension
