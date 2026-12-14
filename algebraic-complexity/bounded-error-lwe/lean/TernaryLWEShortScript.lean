import TernaryLWE
import TernaryLWEFourCount

/-! A capped derivation admits a short explicit polynomial-calculus list.
Keep a maximal set of independent lines. Each additional multiplication
needs at most one linear combination of the selected lines. -/
namespace TernaryLWE.Four
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {n d : ℕ}
local notation "P" => MvPolynomial (Fin n) F

def columns (n d : ℕ) := (d+1)*(n+d+1)^d
def scriptBound (n d : ℕ) :=
  let B := columns n d
  ((B+2)*B + B+1)*B

def exponents (n d : ℕ) :=
  (Finset.range (d+1)).biUnion fun i => (Finset.univ : Finset (Fin n)).finsuppAntidiag i

theorem exponents_card : (exponents n d).card ≤ columns n d := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ Finset.range (d+1), (n+d+1)^d := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ,Fintype.card_fin]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : n+i-1 ≤ n+d+1) i).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    _ = _ := by simp [columns]

theorem support_bound {p : P} (h : p.totalDegree ≤ d) : p.support ⊆ exponents n d := by
  intro u hu
  have le : Finsupp.degree u ≤ d := (le_totalDegree hu).trans h
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr le),
    Finset.mem_finsuppAntidiag.mpr ⟨(degree_sum u).symm,Finset.subset_univ _⟩⟩

theorem columns_rank :
    Module.finrank F (restrictTotalDegree (Fin n) F d) ≤ columns n d := by
  let S := (exponents n d).image (fun u => monomial u (1 : F))
  have sub : restrictTotalDegree (Fin n) F d ≤ Submodule.span F (S : Set P) := by
    intro p hp
    have supp := support_bound ((mem_restrictTotalDegree _ _ _).mp hp)
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro u hu
    have h : monomial u (1:F) ∈ Submodule.span F (S : Set P) :=
      Submodule.subset_span (Finset.mem_image.mpr ⟨u,supp hu,rfl⟩)
    simpa [smul_monomial] using (Submodule.span F (S : Set P)).smul_mem (p.coeff u) h
  apply (Submodule.finrank_mono sub).trans
  apply (finrank_span_le_card (R := F) (S : Set P)).trans
  simpa using (Finset.card_image_le (s := exponents n d)
    (f := fun u => monomial u (1:F))).trans exponents_card

def Fits (d : ℕ) (rows : List P) := ∀ p ∈ rows, p.totalDegree ≤ d

theorem fits_cons {u : P} {rows : List P} (du : u.totalDegree ≤ d) (h : Fits d rows) :
    Fits d (u :: rows) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | m
  · exact du
  exact h v m

theorem size_bound {rows : List P} (h : Fits d rows) : size rows ≤ rows.length * columns n d := by
  induction rows with
  | nil => simp [size]
  | cons u us ih =>
    have head := (Finset.card_le_card (support_bound (h u List.mem_cons_self))).trans exponents_card
    have tail := ih (fun p hp => h _ (List.mem_cons_of_mem u hp))
    change u.support.card + size us ≤ (us.length+1) * columns n d
    rw [Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add tail head

variable {I : Set (MvPolynomial (Fin n) F)} {rows : List (MvPolynomial (Fin n) F)}

theorem emit_sum (v : Script I rows) (fits : Fits d rows) {anchor : P}
    (used : anchor ∈ rows) (f : P → F) (s : Finset P) (hs : ∀ a ∈ s, a ∈ rows) :
    ∃ ys, Script I ys ∧ Fits d ys ∧ rows ⊆ ys ∧ (∑ u ∈ s, f u • u) ∈ ys ∧
      ys.length ≤ rows.length + s.card + 1 := by
  induction s using Finset.induction_on with
  | empty =>
    have z : Script I (0 :: rows) := by simpa using v.combine used used 0 0
    exact ⟨_,z,fits_cons (by simp) fits,List.subset_cons_self ..,by simp,by simp⟩
  | @insert a s ne ih =>
    obtain ⟨ys,ok,h,sub,m,len⟩ := ih (fun u hu => hs _ (Finset.mem_insert_of_mem hu))
    have ma := sub (hs a (Finset.mem_insert_self ..))
    rw [Finset.sum_insert ne,Finset.card_insert_of_notMem ne]
    have w := ok.combine ma m (f a) 1
    rw [one_smul] at w
    exact ⟨_,w,fits_cons ((totalDegree_add _ _).trans (max_le
      ((totalDegree_smul_le _ _).trans (h _ ma)) (h _ m))) h,
      List.subset_cons_of_subset _ sub, List.mem_cons_self, by rw [List.length_cons]; omega⟩

theorem emit_span (v : Script I rows) (fits : Fits d rows)
    {s : Finset P} (hs : ∀ a ∈ s, a ∈ rows) {p : P} (nz : p ≠ 0)
    (mem : p ∈ Submodule.span F (s : Set P)) :
    ∃ ys, Script I ys ∧ Fits d ys ∧ rows ⊆ ys ∧ p ∈ ys ∧ ys.length ≤ rows.length + s.card + 1 := by
  obtain ⟨f,_,eq⟩ := Submodule.mem_span_finset.mp mem
  obtain ⟨a,ha⟩ := Finset.nonempty_of_ne_empty (s := s) (by
    intro he
    rw [he,Finset.sum_empty] at eq
    exact nz eq.symm)
  rw [← eq]
  exact emit_sum v fits (hs _ ha) f s hs


def Built (I : Set P) (d k : ℕ) : Prop :=
  ∃ (s : Finset P) (xs : List P), s.card = k ∧ k ≤ Module.finrank F (Submodule.span F (s : Set P)) ∧
    Script I xs ∧ Fits d xs ∧ (∀ u ∈ s, u ∈ xs) ∧ xs.length ≤ (columns n d+2)*k

theorem built_bound {k : ℕ} (h : Built I d k) : k ≤ columns n d := by
  obtain ⟨s,xs,_,rank,_,fits,used,_⟩ := h
  have sub : Submodule.span F (s : Set P) ≤ restrictTotalDegree _ _ d :=
    Submodule.span_le.mpr fun p hp => (mem_restrictTotalDegree _ _ _).mpr (fits p (used p hp))
  exact rank.trans ((Submodule.finrank_mono sub).trans columns_rank)

theorem maximal (I : Set P) (d : ℕ) :
    ∃ (s : Finset P) (xs : List P), Script I xs ∧ Fits d xs ∧ (∀ u ∈ s, u ∈ xs) ∧
      s.card ≤ columns n d ∧ xs.length ≤ (columns n d+2)*s.card ∧
      cappedSpace I d ≤ Submodule.span F (s : Set P) := by
  classical
  let k := Nat.findGreatest (Built I d) (columns n d)
  have start : Built I d 0 := ⟨∅,[],rfl,Nat.zero_le _,.start,
    fun _ h => by simp at h,by simp,by simp⟩
  have ok : Built I d k := Nat.findGreatest_spec (Nat.zero_le _) start
  have bound := built_bound ok
  obtain ⟨s,xs,eq,rank,script,fits,used,len⟩ := ok
  let W := Submodule.span F (s : Set P)
  have add (a : P) (ys : List P) (extend : xs ⊆ ys) (valid : Script I ys)
      (small : Fits d ys) (occurs : a ∈ ys) (cost : ys.length ≤ xs.length + columns n d + 2) :
      a ∈ W := by
    by_contra miss
    have ne : a ∉ s := fun hs => miss (Submodule.subset_span hs)
    let T := Submodule.span F ((insert a s : Finset P) : Set P)
    have lt : W < T := by
      refine lt_of_le_not_ge (Submodule.span_mono ?_) ?_
      · exact fun _ h => Finset.mem_insert_of_mem h
      · exact fun h => miss (h (Submodule.subset_span (Finset.mem_insert_self _ _)))
    have more : Built I d (k+1) := by
      refine ⟨insert a s,ys,by rw [Finset.card_insert_of_notMem ne,eq],
        lt_of_le_of_lt rank (Submodule.finrank_lt_finrank_of_lt lt),valid,small,?_,?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | m
        · exact occurs
        exact extend (used _ m)
      rw [Nat.mul_add,mul_one]
      omega
    have big : k+1 ≤ k := Nat.le_findGreatest (built_bound more) more
    omega
  refine ⟨s,xs,script,fits,used,eq.trans_le bound,by rwa [eq],?_⟩
  rw [cappedSpace_eq_coordinateSpace]
  intro f hf
  change Derivable (cappedSeeds I d) (fun i f => (X i*f).totalDegree ≤ d)
    (fun i => LinearMap.mulLeft F (X i)) f at hf
  induction hf with
  | seed h =>
    rcases Set.mem_insert_iff.mp h with rfl | ⟨m,db⟩
    · exact W.zero_mem
    exact add _ _ (List.subset_cons_self ..) (script.input m) (fits_cons db fits)
      List.mem_cons_self (by rw [List.length_cons]; omega)
  | add _ _ ih i' => exact W.add_mem ih i'
  | smul a _ ih => exact W.smul_mem a ih
  | @mul i p h _ ih =>
    change X i * p ∈ W
    by_cases hz : p = 0
    · simp [hz]
    obtain ⟨ys,v,hf,sub,mem,sz⟩ := emit_span script fits used hz ih
    exact add _ _ (List.subset_cons_of_subset _ sub) (v.multiply mem i) (fits_cons h hf)
      List.mem_cons_self (by rw [List.length_cons]; omega)

/-- This uses precisely the list calculus and size function in the lower bound. -/
theorem compress {p : P} (nz : p ≠ 0) (mem : p ∈ cappedSpace I d) :
    ∃ ys, Script I ys ∧ Fits d ys ∧ p ∈ ys ∧ size ys ≤ scriptBound n d := by
  obtain ⟨s,xs,v,h,old,card,len,cover⟩ := maximal I d
  obtain ⟨ys,ok,hf,_,m,cost⟩ := emit_span v h old nz (cover mem)
  refine ⟨ys,ok,hf,m,(size_bound hf).trans (Nat.mul_le_mul_right _ ?_)⟩
  have count := len.trans (Nat.mul_le_mul_left _ card)
  omega

end
end TernaryLWE.Four

