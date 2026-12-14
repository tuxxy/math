import TernaryLWEPerturb
import TernaryLWESparse

/-! Pad a block witness by zero coordinates. Then express the packing
of original rows as a scaled projection onto those coordinates. -/
namespace TernaryLWE.Ext
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ρ ι β : Type} [Field F] [Field K]
    [Nonempty τ]

def pad (e : τ ↪ σ) : (τ → K) →ₗ[K] (σ → K) where
  toFun v i := if i ∈ Set.range e then v (Function.invFun e i) else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by ext i; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

theorem pad_on (e : τ ↪ σ) (v : τ → K) (j : τ) : pad e v (e j) = v j := by
  simp [pad,Function.leftInverse_invFun e.injective j]

theorem pad_off (e : τ ↪ σ) (v : τ → K) (i : σ) (hi : i ∉ Set.range e) :
    pad e v i = 0 := by simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right hi]

variable [Fintype τ] [Fintype σ] in
theorem pad_axis (e : τ ↪ σ) (v u : τ → F) : axis (pad e v) (pad e u) = axis v u := by
  simp only [axis,values_at,form,map_sum,map_mul,eval_C,eval_X]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro j h
    rw [pad_off e _ j h,zero_mul]
  · intro j
    rw [pad_on,pad_on]

theorem pad_based (e : τ ↪ σ) {block : τ → β} {T : Finset β} {v : τ → F}
    (h : Based block T v) : Based (block ∘ Function.invFun e) T (pad e v) := by
  intro i hi
  by_cases he : i ∈ Set.range e
  · exact (ite_eq_left he).trans (h _ hi)
  exact pad_off e v i he

variable [Fintype τ] [Fintype σ] in
theorem pad_exact [Fintype F] [CharP F (Fintype.card F)] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] [Fintype β] [DecidableEq β] (e : τ ↪ σ)
    (A : ι → τ → F) {D t : ℕ} (hq : Fintype.card F = 2*t+3)
    {block : τ → β} {edge : ι → Finset β} (arity : ∀ i, (edge i).card ≤ 3)
    (based : ∀ i, Based block (edge i) (A i))
    (dirs : ∀ T : Finset β, T.card ≤ D → Directions A block edge (inside edge T)) :
    ExactThrough (pad e ∘ A) t D := by
  apply block_exactness D t hq arity (fun i => pad_based e (based i))
  intro T dt i hi
  obtain ⟨w,cover,dual,off⟩ := dirs T dt i hi
  refine ⟨pad e ∘ w,?_,?_,?_⟩
  · intro c hc
    obtain ⟨l,hl⟩ := cover c hc
    exact ⟨l,pad_based e hl⟩
  · intro l
    exact (pad_axis e _ _).trans (dual l)
  · intro j hj ne l
    exact (pad_axis e _ _).trans (off j hj ne l)

variable {b : ℕ} [Algebra F K]

def firstSlot (slots : (τ × Fin b) ⊕ ρ ≃ σ) (r : Fin b) : τ ↪ σ where
  toFun j := slots (.inl (j,r))
  inj' := by intro i j h; simpa using slots.injective h

def bundle (slots : (τ × Fin b) ⊕ ρ ≃ σ) (B : Module.Basis (Fin b) F K) :
    (σ → K) →ₗ[K] (τ → K) where
  toFun v j := ∑ r : Fin b, v (slots (.inl (j,r))) * B r
  map_add' x y := by ext j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext j; simp [mul_assoc,Finset.mul_sum]

theorem bundle_pad (slots : (τ × Fin b) ⊕ ρ ≃ σ) (B : Module.Basis (Fin b) F K)
    (r : Fin b) (u : τ → K) :
    bundle slots B (pad (firstSlot slots r) u) = B r • u := by
  ext j
  change (∑ l, pad (firstSlot slots r) u (slots (.inl (j,l))) * B l) = B r * u j
  rw [Finset.sum_eq_single r]
  · change pad (firstSlot slots r) u (firstSlot slots r j) * _ = _
    rw [pad_on,mul_comm]
  · intro l _ ne
    rw [pad_off,zero_mul]
    rintro ⟨j',eq⟩
    change slots (.inl (j',r)) = _ at eq
    exact ne (congrArg Prod.snd (Sum.inl.inj (slots.injective eq))).symm
  · simp

theorem scaled_bundle (slots : (τ × Fin b) ⊕ ρ ≃ σ) (B : Module.Basis (Fin b) F K)
    (r : Fin b) (u : σ → K) :
    let L := (pad (firstSlot slots r)).comp (bundle slots B)
    L (L u) = B r • L u := by
  simp only [LinearMap.comp_apply,bundle_pad,map_smul]

end
end TernaryLWE.Ext
