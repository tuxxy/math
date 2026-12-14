import TernaryLWEWitness

/-! Dense bipartite and tripartite specializations with explicitly
bounded block width. All coefficients in the conclusion are in ZMod q. -/
namespace TernaryLWE
open SemaevLastFall TernaryLWEFilteredClosure
noncomputable section

variable {ι γ : Type} [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
  {r D : ℕ}

def denseEdge (rows : ι ↪ (Fin (r+1) → γ)) (i : ι) (l : Fin 3) : Fin (r+1) × γ :=
  let j : Fin (r+1) := ⟨l.val % (r+1),Nat.mod_lt _ (by omega)⟩
  (j, rows i j)

omit [Fintype ι] [Fintype γ] [DecidableEq ι] in
theorem dense_mem (rows : ι ↪ (Fin (r+1) → γ)) (hr : r ≤ 2)
    (i : ι) (c : Fin (r+1) × γ) :
    c ∈ triple (denseEdge rows) i ↔ c.2 = rows i c.1 := by
  constructor
  · intro h
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  · intro h
    refine Finset.mem_image.mpr ⟨⟨c.1.val,by omega⟩, Finset.mem_univ _, ?_⟩
    have hh : (⟨c.1.val % (r+1), Nat.mod_lt _ (by omega)⟩ : Fin (r+1)) = c.1 :=
      Fin.ext (Nat.mod_eq_of_lt c.1.isLt)
    simp only [denseEdge,hh,← h]

omit [Fintype γ] [DecidableEq ι] in
theorem dense_width (rows : ι ↪ (Fin (r+1) → γ)) (hr : r ≤ 2) (D : ℕ) :
    width (triple (denseEdge rows)) D (D^r) := by
  intro T dt c
  let I := incident (triple (denseEdge rows)) T c
  have full (i : ↥I) (j : Fin (r+1)) : (j,rows i.val j) ∈ T := by
    have sub := (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).2
    exact sub ((dense_mem rows hr i.val _).mpr rfl)
  let rest : ↥I → Fin r → ↥T := fun i j =>
    ⟨(c.1.succAbove j,rows i.val (c.1.succAbove j)),full i _⟩
  have root (i : ↥I) : c.2 = rows i.val c.1 :=
    (dense_mem rows hr i.val c).mp (Finset.mem_filter.mp i.property).2
  have inj : Function.Injective rest := by
    intro i j h
    apply Subtype.ext
    apply rows.injective
    funext l
    by_cases hl : l = c.1
    · rw [hl,← root i,← root j]
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hl
    exact congrArg (fun x : ↥T => x.val.2) (congrFun h a)
  have hc := Fintype.card_le_of_injective rest inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at hc
  exact hc.trans (Nat.pow_le_pow_left dt _)

abbrev DenseVars (r l D b : ℕ) := (Fin (r+1) × Fin l) × Fin (D^r) × Fin b

theorem dense_variables (r l D b : ℕ) :
    Fintype.card (DenseVars r l D b) = (r+1) * l * (D^r * b) := by
  simp [DenseVars]

/-- For q^b ≥ m and l^(r+1) ≥ m, there is a good matrix with m rows
on (r+1) l D^r b variables, for either r = 1 or r = 2. -/
theorem dense_exact (q : ℕ) [Fact (Nat.Prime q)] (m l b D t r : ℕ)
    (hq : q = 2*t+3) (hr : r ≤ 2) (hb : b ≠ 0) (lb : m ≤ q^b) (lm : m ≤ l^(r+1)) :
    ∃ A : Fin m → DenseVars r l D b → ZMod q, ExactThrough A t D := by
  let K := GaloisField q b
  let : Fintype K := Fintype.ofFinite K
  let : CharP (ZMod q) (Fintype.card (ZMod q)) := by rw [ZMod.card]; infer_instance
  let B : Module.Basis (Fin b) (ZMod q) K :=
    Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q hb)
  obtain ⟨label⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card K by
      rw [Fintype.card_fin,field_card B,ZMod.card]; exact lb)
  obtain ⟨rows⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin (r+1) → Fin l) by
      simpa using lm)
  exact ⟨_,witness_exact B label _ (by rw [ZMod.card]; exact hq) (dense_width rows hr D)⟩

theorem dense_degree (q : ℕ) [Fact (Nat.Prime q)] (m l b D t r : ℕ)
    (hq : q = 2*t+3) (hr : r ≤ 2) (hb : b ≠ 0) (lb : m ≤ q^b) (lm : m ≤ l^(r+1))
    (hd : 3 ≤ D) :
    ∃ A : Fin m → DenseVars r l D b → ZMod q,
      Hard (system A) D ∧ ∀ y d, d ≤ D → cappedSpace (system A y) d = directSpan (system A y) d := by
  obtain ⟨A,hA⟩ := dense_exact q m l b D t r hq hr hb lb lm
  have card : Fintype.card (ZMod q) = 2*t+3 := by rw [ZMod.card]; exact hq
  exact ⟨A,degree_exclusion A card hd hA,fun y _ h => capped_eq_direct A y card hd hA h⟩

end
end TernaryLWE
