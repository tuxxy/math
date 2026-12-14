import Obstruction

/-! The exact failure condition is a strict rank inequality. A
nontrivial kernel of the top coefficient matrix alone is insufficient. -/
namespace TernaryLWE.Extension
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
open Module
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {f g : FaceFn σ F} {p : MvPolynomial σ F}

/-- Values on discarded faces are unconstrained in every space.
They contribute the same dimension to both sides of the test. -/
def faceSpan (L : Finset σ → Prop) (A : ι → σ → F) (b : ι → F) (x : σ → F)
    (d : ℕ) : Submodule F (FaceFn σ F) where
  carrier := {f | Rep L A b x d f}
  zero_mem' := rep_zero
  add_mem' := fun hf hg => Rep.add hf hg
  smul_mem' := fun a _ h => Rep.smul a h

def readTop (L : Finset σ → Prop) (F : Type) [Field F] (d : ℕ) :
    FaceFn σ F →ₗ[F] FaceFn σ F where
  toFun f U := if L U ∧ U.card = d+3 then alt U f else 0
  map_add' f g := by ext U; simp; split <;> simp
  map_smul' a f := by ext U; simp

omit [Fintype σ] [DecidableEq σ] in
lemma read_iff : f ∈ LinearMap.ker (readTop L F d) ↔
    ∀ U, L U → U.card = d+3 → alt U f = 0 := by
  rw [LinearMap.mem_ker,funext_iff]
  simp [readTop]

lemma lower_inside (th : Thick L s B) : faceSpan L A b x d ≤
    faceSpan L A b x (d+1) ⊓ LinearMap.ker (readTop L F d) := by
  intro f hf
  obtain ⟨c,hc,he⟩ := (show Rep L A b x d f from hf)
  refine ⟨⟨c,fun T ne => ⟨(hc T ne).1,(hc T ne).2.trans (Nat.lt_succ_self _)⟩,he⟩,
    read_iff.mpr ?_⟩
  intro U hu len
  exact (alt_congr th he hu).trans (table_short hc len)

omit [DecidableEq σ] in
lemma rank_formula (W : Submodule F (FaceFn σ F)) (M : FaceFn σ F →ₗ[F] FaceFn σ F) :
    finrank F (W.map M) + finrank F (W ⊓ LinearMap.ker M : Submodule F (FaceFn σ F)) =
      finrank F W := by
  have eq := LinearMap.finrank_range_add_finrank_ker (M.comp W.subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp] at eq
  have e : Submodule.comap W.subtype (LinearMap.ker M) =
      Submodule.comap W.subtype (W ⊓ LinearMap.ker M) := by
    ext z
    exact ⟨fun h => ⟨z.property,h⟩,fun h => h.2⟩
  rw [e,(Submodule.comapSubtypeEquivOfLe (inf_le_left :
    W ⊓ LinearMap.ker M ≤ W)).finrank_eq] at eq
  exact eq

def RankDefect (L : Finset σ → Prop) (A : ι → σ → F) (b : ι → F)
    (x : σ → F) (d : ℕ) :=
  let W := faceSpan L A b x (d+1)
  finrank F (W.map (readTop L F d)) + finrank F (faceSpan L A b x d) < finrank F W

theorem defect_iff (th : Thick L s B) :
    RankDefect L A b x d ↔ ∃ c, Fall L A b x d c := by
  let W := faceSpan L A b x (d+1)
  let V := faceSpan L A b x d
  let K := W ⊓ LinearMap.ker (readTop L F d)
  have incl : V ≤ K := lower_inside th
  have dim : finrank F (W.map (readTop L F d)) + finrank F K = finrank F W :=
    rank_formula W (readTop L F d)
  change finrank F (W.map (readTop L F d)) + finrank F V < finrank F W ↔ _
  constructor
  · intro lt
    by_contra! none
    have back : K ≤ V := by
      intro f hf
      exact descend th none hf.1 (read_iff.mp hf.2)
    have := Submodule.finrank_mono back
    omega
  rintro ⟨c,h⟩
  have hk : render A b x c ∈ K := by
    refine ⟨⟨c,?_,fun _ _ => rfl⟩,read_iff.mpr h.cancel⟩
    exact fun T nt => ⟨(h.layer T nt).1,by rw [(h.layer T nt).2]; omega⟩
  by_contra! ge
  have eq : V = K := Submodule.eq_of_le_of_finrank_le incl (by omega)
  exact h.essential (show render A b x c ∈ V from eq.symm ▸ hk)

end
end TernaryLWE.Extension
