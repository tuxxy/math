import Lift

/-! A rank defect requires a surviving leading cancellation outside
the shifted commutation space. No offset or scale occurs in this test. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

variable [DecidableEq ι]

def boundaries (L : Finset σ → Prop) (A : ι → σ → F) (d : ℕ) :=
  Submodule.span F {c : Table σ ι F |
    ∃ W : Finset σ, W.card+3 = d ∧ ∃ i j, c = generator L A W i j}

theorem lower_commutations (th : Thick L s B) (b : ι → F) (x : σ → F) :
    boundaries L A d ≤ (faceSpan L A b x d).comap ((render A b x).comp (scale x)) := by
  apply Submodule.span_le.mpr
  rintro c ⟨W,rfl,i,j,rfl⟩
  exact lift_generator th W i j

def Extra (L : Finset σ → Prop) (A : ι → σ → F) (d : ℕ) :=
  ∃ c : Table σ ι F, (∀ T, c T ≠ 0 → L T ∧ T.card = d) ∧
    (∀ U, L U → U.card = d+3 → alt U (render A 0 1 c) = 0) ∧
    c ∉ boundaries L A d

theorem beyond_pairs (th : Thick L s B) (hx : ∀ i, x i ≠ 0)
    (defect : RankDefect L A b x d) : Extra L A d := by
  obtain ⟨c,h⟩ := (defect_iff th).mp defect
  let v : Table σ ι F := fun T => (weight x T)⁻¹ • c T
  have eq : scale x v = c := by
    funext T
    exact smul_inv_smul₀ (weight_ne hx T) _
  have level (T) (ne : v T ≠ 0) : L T ∧ T.card = d :=
    h.layer T (fun z => ne (by simp [v,z]))
  refine ⟨v,level,?_,?_⟩
  · intro U hu len
    apply mul_left_cancel₀ (weight_ne hx U)
    rw [← top_normalize A b x v (fun T nt => (level T nt).2) len,eq,mul_zero]
    exact h.cancel _ hu len
  intro mem
  have low : Rep L A b x d (render A b x (scale x v)) :=
    lower_commutations th b x mem
  rw [eq] at low
  exact h.essential low

open Filter

variable {n m q k : ℕ} [Fact (Nat.Prime q)]

def HigherExtra (k : ℕ) (A : Fin m → Fin n → ZMod q) :=
  ∃ H : Family (Fin n), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = (k+1)+3) ∧
    ∃ j, 3 ≤ j ∧ j ≤ k+1 ∧ Extra (survives H ((k+1)+3) (radius n (k+1))) A j

theorem gap_homogeneous {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (First.ProductProof (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) +
        n^a * count (HigherExtra (n:=n) (q:=q n) (m:=gapSamples n) k) := by
  filter_upwards [First.gap_third hκ q law hk a,room_law (k+1),eventually_ge_atTop 1]
    with n est room hn
  obtain ⟨pos,lg,_⟩ := room
  apply est.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply First.count_le
  rintro A ⟨H,hm,all,b,x,hx,j,lo,hi,bad⟩
  have th := thick_survives all pos (by
    rw [show (k+1)+3-2=k+1+1 by omega]
    exact (hm.trans (Nat.pow_le_pow_right hn (Nat.le_succ k))).trans_lt lg)
  exact ⟨H,hm,all,j,lo,hi,beyond_pairs th hx bad⟩

/-- Sufficient estimate, still conditional. -/
theorem gap_if_exact {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 0 < k) (a : ℕ)
    (rare : ∀ᶠ n in atTop,
      n^(a+1) * count (HigherExtra (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n))) :
    ∀ᶠ n in atTop,
      n^a * count (PolyProof (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) := by
  filter_upwards [gap_homogeneous hκ q law hk (a+1),rare,eventually_ge_atTop 2]
    with n est extra hn
  have joint := est.trans (Nat.add_le_add_left extra _)
  rw [← two_mul, pow_succ,mul_comm (n^a),mul_assoc] at joint
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  apply le_trans _ joint
  apply Nat.mul_le_mul hn
  apply Nat.mul_le_mul_left
  apply First.count_le
  rintro A ⟨b,rows,p,valid,mem,ne,le,cheap⟩
  obtain ⟨v,paid,cost⟩ := bill valid
  exact ⟨b,rows,v,paid,cost.trans cheap,p,mem,ne,le⟩

end
end TernaryLWE.Extension.Homogeneous
