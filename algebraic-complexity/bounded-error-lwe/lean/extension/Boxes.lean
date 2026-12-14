import Multiplication
import Quartic

/-! The cube-distance condition reduces to testing disjoint boxes.
With one coordinate from each part no two ordered triples can collapse
to the same monomial support. -/
namespace TernaryLWE.Extension
open MvPolynomial
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [DecidableEq σ] [Fintype σ] [Fintype ι]
  {N r w : ℕ}

abbrev Box (σ : Type) (N : ℕ) := (Fin 3 × Fin N) ↪ σ

def boxLabel (u : Box σ N) (z : Fin N × Fin N × Fin N) : Finset σ :=
  {u (0,z.1), u (1,z.2.1), u (2,z.2.2)}

def cell (A : ι → σ → F) (c : ι → F) (u : Box σ N) (z : Fin N × Fin N × Fin N) :=
  entry A c (u (0,z.1)) (u (1,z.2.1)) (u (2,z.2.2))

def BoxDistance (A : ι → σ → F) (N w : ℕ) :=
  ∀ c : ι → F, c ≠ 0 → ∀ u : Box σ N, w ≤ count (fun z => cell A c u z ≠ 0)

omit [Fintype σ] in
lemma label_injective (u : Box σ N) : Function.Injective (boxLabel u) := by
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩ h
  have ha : u (0,i) ∈ boxLabel u (a,b,c) := by rw [← h]; simp [boxLabel]
  have hb : u (1,j) ∈ boxLabel u (a,b,c) := by rw [← h]; simp [boxLabel]
  have hc : u (2,k) ∈ boxLabel u (a,b,c) := by rw [← h]; simp [boxLabel]
  simp [boxLabel, u.injective.eq_iff] at ha hb hc
  simp [ha,hb,hc]

theorem of_boxes {A : ι → σ → F} (room : 3*N+r ≤ Fintype.card σ)
    (dist : BoxDistance A N w) : Distance A r w := by
  intro c nz S hs
  have le : Fintype.card (Fin 3 × Fin N) ≤ Fintype.card ↥(Finset.univ \ S) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let u : Box σ N := ⟨fun j => (e j).val,
    fun _ _ h => e.injective (Subtype.ext h)⟩
  have avoids (j) : u j ∉ S := (Finset.mem_sdiff.mp (e j).property).2
  apply (dist c nz u).trans
  have lands (z) (h : cell A c u z ≠ 0) : boxLabel u z ∈ triples A c S := by
    rcases z with ⟨i,j,k⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,u (0,i),u (1,j),u (2,k),
      avoids _,avoids _,avoids _,?_,?_,?_,rfl,h⟩ <;> simp [u.injective.eq_iff]
  rw [count_eq, ← Fintype.card_coe (triples A c S), ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun z => ⟨boxLabel u z.val, lands z.val z.property⟩)
    (fun _ _ h => Subtype.ext (label_injective u (Subtype.mk.inj h)))

/-- At side N=floor(n/4), requiring N³/1024 nonzero entries per box
gives a quartic charge for variable multiplications alone. -/
theorem quartic_products {n m : ℕ} [Fintype F] [DecidableEq F]
    (three : (ternary F).card = 3) (six : (6:F) ≠ 0)
    {A : Fin m → Fin n → F} {b : Fin m → F} (hn : 64 ≤ n)
    (dist : BoxDistance A (n/4) (((n/4)^3+1023)/1024))
    {rows : List (MvPolynomial (Fin n) F)} {v : ℕ}
    (h : Paid (system A b) rows v) {p : MvPolynomial (Fin n) F}
    (appears : p ∈ rows) (nz : p ≠ 0) (low : p.totalDegree ≤ 2) :
    n^4 ≤ (5^4*1024)*v := by
  have room : 3*(n/4)+n/4 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have cost := multiplication_cost three six (of_boxes room dist) h appears nz low
  calc
    _ ≤ (5*(n/4))^4 := Nat.pow_le_pow_left (by omega) _
    _ = 5^4 * ((n/4) * (n/4)^3) := by ring
    _ ≤ 5^4 * ((n/4) * (1024*(((n/4)^3+1023)/1024))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 5^4*1024 * ((n/4) * (((n/4)^3+1023)/1024)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ cost
end
end TernaryLWE.Extension
