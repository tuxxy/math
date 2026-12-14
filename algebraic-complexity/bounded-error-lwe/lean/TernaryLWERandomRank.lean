import TernaryLWEPadding

/-! A rank estimate for iid uniform rows from any small block witness.
All variables used by the witness are packed independently. -/
namespace TernaryLWE.Ext
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ρ ι β : Type} [Field F] [Field K] [Algebra F K]
    [Nonempty τ] {n b D t : ℕ}

def embedVars (K : Type) [Field K] (e : τ ↪ σ) (labels : Fin n ≃ ι × τ) (u : ι × σ) :
    MvPolynomial (Fin n) K :=
  if u.2 ∈ Set.range e then X (labels.symm (u.1,Function.invFun e u.2)) else 0

theorem embed_degree (e : τ ↪ σ) (labels : Fin n ≃ ι × τ) (u : ι × σ) :
    (embedVars K e labels u).totalDegree ≤ 1 := by unfold embedVars; split <;> simp

theorem embed_eval (P : MvPolynomial (ι × σ) K) (e : τ ↪ σ) (labels : Fin n ≃ ι × τ)
    (x : Fin n → K) :
    eval x (aeval (embedVars K e labels) P) =
      eval (Function.uncurry (pad e ∘ (fun i j => x (labels.symm (i,j))))) P := by
  rw [eval_subst]
  apply congrArg (fun y => eval y P)
  funext u
  by_cases hu : u.2 ∈ Set.range e
  · simp only [embedVars,ite_eq_left hu,eval_X,Function.uncurry,Function.comp_apply,
      pad,LinearMap.coe_mk,AddHom.coe_mk]
  · simp only [embedVars,ite_eq_right hu,map_zero,Function.uncurry,Function.comp_apply,
      pad_off _ _ _ hu]

theorem embed_up (e : τ ↪ σ) (A : ι → τ → F) :
    pad e ∘ liftRows K A = liftRows K (pad e ∘ A) := by
  ext i j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨z,rfl⟩ := hj
    simp [liftRows,pad_on]
  · simp [liftRows,pad_off _ _ j hj]

def cost (q n m D : ℕ) := D * (m * (n+1)^D * q)

variable [Fintype F] [Fintype K] [DecidableEq K] [ExpChar K (Fintype.card F)]
    [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

theorem packed_rank (slots : (τ × Fin b) ⊕ ρ ≃ σ) (B : Module.Basis (Fin b) F K)
    (r : Fin b) (hq : Fintype.card F = 2*t+3)
    (A₀ : ι → τ → F) (witness : ExactThrough (pad (firstSlot slots r) ∘ A₀) t D)
    [Fintype τ] :
    Fintype.card F ^ b * count (fun A : ι → σ → F => ¬ExactThrough A t D) ≤
      (cost (Fintype.card F) (Fintype.card σ) (Fintype.card ι) D + 2) *
        Fintype.card (ι → σ → F) := by
  let e := firstSlot slots r
  let U := cost (Fintype.card F) (Fintype.card σ) (Fintype.card ι) D
  rw [← field_card B]
  by_cases small : Fintype.card K ≤ U + 2
  · apply Nat.mul_le_mul small
    rw [count_eq,← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  let labels := (Fintype.equivFin (ι × τ)).symm
  have he : Through F (liftRows K (pad e ∘ A₀)) t D :=
    fun k hk => extend_exact B _ (witness k hk)
  obtain ⟨P,ep,dp,pass⟩ := all_guard F _ hq he
  let Q := aeval (embedVars K e labels) P
  have dq : Q.totalDegree ≤ U := (subst_degree P _ (embed_degree e labels)).trans dp
  have nz : Q ≠ 0 := by
    intro z
    let x := fun l => Function.uncurry (liftRows K A₀) (labels l)
    have h := embed_eval P e labels x
    change eval x Q = _ at h
    have eq : (fun i j => x (labels.symm (i,j))) = liftRows K A₀ := by
      ext i j; simp [x]
    rw [eq,embed_up,ep,z,map_zero] at h
    exact zero_ne_one h
  apply le_trans _ (Nat.mul_le_mul_right _ (dq.trans (Nat.le_add_right U 2)))
  apply packed_count (packRows slots B labels) _ Q nz
  intro A bad
  by_contra hn
  apply bad
  let L := (pad e).comp (bundle slots B)
  have size : P.totalDegree + 2 < Fintype.card K :=
    (Nat.add_le_add_right dp 2).trans_lt (lt_of_not_ge small)
  apply lift_packed F L (B r) (scaled_bundle slots B r) P size pass A
  unfold Q at hn
  rw [embed_eval] at hn
  have eq : (fun i j => (packRows slots B labels A).1 (labels.symm (i,j))) =
      bundle slots B ∘ liftRows K A := by
    ext i j
    rw [packRows_apply]
    simp only [Equiv.apply_symm_apply,Algebra.smul_def,Function.comp_apply,bundle,
      LinearMap.coe_mk,AddHom.coe_mk,liftRows]
  rw [eq] at hn
  exact hn

end
end TernaryLWE.Ext
