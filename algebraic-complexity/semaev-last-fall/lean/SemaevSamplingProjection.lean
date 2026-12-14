module

public import SemaevCapped
public import SemaevSampling
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Multiplicity profiles and the actual solution projection

The profile of a tuple remembers its support in increasing grid order and
the positive multiplicity of each selected index. The permutation argument
is independent of elliptic curves.
-/

@[expose] public section

namespace SemaevLastFall

open Function
open scoped BigOperators

abbrev CountedGridProfile (N r : ℕ) := Σ k : Fin r, GridProfile N r k

namespace CountedGridProfile

variable {N r : ℕ}

/-- The set of grid positions that occur in the profile. -/
def support (p : CountedGridProfile N r) : Finset (Fin N) := p.2.1.val

theorem card_support (p : CountedGridProfile N r) : p.support.card = r - p.1.val :=
  (Finset.mem_powersetCard.mp p.2.1.property).2

/-- The support positions enumerated in increasing order. -/
def select (p : CountedGridProfile N r) : Fin (r - p.1.val) ↪ Fin N :=
  (p.support.orderEmbOfFin p.card_support).toEmbedding

theorem select_mem_support (p : CountedGridProfile N r) (j : Fin (r - p.1.val)) :
    p.select j ∈ p.support :=
  p.support.orderEmbOfFin_mem p.card_support j

/-- Positive multiplicities in the order of the selected grid positions. -/
def multiplicities (p : CountedGridProfile N r) : Fin (r - p.1.val) → ℕ :=
  fun j => p.2.2.val.blocksFun (Fin.cast p.2.2.property.symm j)

theorem multiplicities_pos (p : CountedGridProfile N r) (j : Fin (r - p.1.val)) :
    0 < p.multiplicities j := p.2.2.val.blocks_pos (p.2.2.val.blocksFun_mem_blocks _)

theorem sum_multiplicities (p : CountedGridProfile N r) : ∑ j, p.multiplicities j = r := by
  unfold multiplicities
  calc
    (∑ j : Fin (r - p.1.val), p.2.2.val.blocksFun (finCongr p.2.2.property.symm j))
        = ∑ j : Fin p.2.2.val.length, p.2.2.val.blocksFun j :=
      (finCongr p.2.2.property.symm).sum_comp _
    _ = r := p.2.2.val.sum_blocksFun

/-- A canonical tuple listing the copies of each selected label contiguously. -/
def representative (p : CountedGridProfile N r) : Fin r → Fin N :=
  fun i => p.select (Fin.cast p.2.2.property (p.2.2.val.index i))

theorem representative_mem_support (p : CountedGridProfile N r) (i : Fin r) :
    p.representative i ∈ p.support :=
  p.select_mem_support _

theorem mem_support_iff_exists_representative (p : CountedGridProfile N r) (x : Fin N) :
    x ∈ p.support ↔ ∃ i, p.representative i = x := by
  constructor
  · intro hx
    let j := (p.support.orderIsoOfFin p.card_support).symm ⟨x, hx⟩
    let k := Fin.cast p.2.2.property.symm j
    have hpos : 0 < p.2.2.val.blocksFun k :=
      p.2.2.val.blocks_pos (p.2.2.val.blocksFun_mem_blocks k)
    refine ⟨p.2.2.val.embedding k ⟨0, hpos⟩, ?_⟩
    unfold representative
    rw [Composition.index_embedding]
    have hc : Fin.cast p.2.2.property k = j := Fin.ext rfl
    rw [hc]
    exact congrArg Subtype.val ((p.support.orderIsoOfFin p.card_support).apply_symm_apply ⟨x, hx⟩)
  · rintro ⟨i, rfl⟩
    exact p.representative_mem_support i

private theorem groupByFibre {j : ℕ} (rank : Fin r → Fin j) (surjective : Surjective rank) :
    ∃ c : Composition r, ∃ hlen : c.length = j, ∃ e : Equiv.Perm (Fin r),
      ∀ i, rank i = Fin.cast hlen (c.index (e i)) := by
  classical
  let m : Fin j → ℕ := fun k => Fintype.card {i : Fin r // rank i = k}
  have hm (k : Fin j) : 0 < m k := by
    obtain ⟨i, hi⟩ := surjective k
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  have hsum : (∑ k, m k) = r := by
    simpa only [Fintype.card_sigma, Fintype.card_fin, m] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv rank)
  let c : Composition r :=
    ⟨List.ofFn m, by
      intro value member
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp member
      exact hm k, by simpa [List.sum_ofFn] using hsum⟩
  have hlen : c.length = j := List.length_ofFn
  let split : Fin r ≃ Σ k : Fin j, Fin (m k) :=
    (Equiv.sigmaFiberEquiv rank).symm.trans
      (Equiv.sigmaCongrRight fun k => Fintype.equivFin _)
  have hblocks (k : Fin j) : m k = c.blocksFun (finCongr hlen.symm k) := by
    unfold Composition.blocksFun
    change m k = (List.ofFn m).get _
    rw [List.get_ofFn]
    rfl
  let reindex : (Σ k : Fin j, Fin (m k)) ≃ Σ k : Fin c.length, Fin (c.blocksFun k) :=
    Equiv.sigmaCongr (finCongr hlen.symm) (fun k => finCongr (hblocks k))
  refine ⟨c, hlen, split.trans (reindex.trans c.blocksFinEquiv), ?_⟩
  intro i
  change rank i = Fin.cast hlen (c.index
    (c.embedding (reindex (split i)).1 (reindex (split i)).2))
  rw [c.index_embedding]
  rfl

/-- Every ordered tuple is a permutation of the representative of an actual
profile from the counting space. -/
theorem exists_permutation_of_representative (hr : 0 < r) (x : Fin r → Fin N) :
    ∃ p : CountedGridProfile N r, ∃ e : Equiv.Perm (Fin r), x = p.representative ∘ e := by
  classical
  let s : Finset (Fin N) := Finset.univ.image x
  let j := s.card
  have hs (i : Fin r) : x i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hj : 0 < j := Finset.card_pos.mpr ⟨x ⟨0, hr⟩, hs _⟩
  have hjr : j ≤ r := by simpa [j, s] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := x))
  let order : Fin j ≃o s := s.orderIsoOfFin rfl
  let rank : Fin r → Fin j := fun i => order.symm ⟨x i, hs i⟩
  have rank_surj : Surjective rank := by
    intro k
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (order k).property
    refine ⟨i, ?_⟩
    have he : (⟨x i, hs i⟩ : s) = order k := Subtype.ext hi
    exact (congrArg order.symm he).trans (order.symm_apply_apply k)
  obtain ⟨c, hlen, e, he⟩ := groupByFibre rank rank_surj
  let k : Fin r := ⟨r - j, by omega⟩
  have hk : j = r - k.val := by dsimp [k]; omega
  let p : CountedGridProfile N r :=
    ⟨k, ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hk⟩⟩, ⟨c, hlen.trans hk⟩⟩⟩
  refine ⟨p, e, ?_⟩
  funext i
  have hdecode (l : Fin j) :
      p.select (Fin.cast hk l) = (order l).val := rfl
  have hcast : Fin.cast p.2.2.property (c.index (e i)) =
      Fin.cast hk (rank i) := by
    rw [he]
    exact Fin.ext rfl
  change x i = p.select (Fin.cast p.2.2.property (c.index (e i)))
  rw [hcast, hdecode]
  exact (congrArg Subtype.val (order.apply_symm_apply ⟨x i, hs i⟩)).symm

end CountedGridProfile

/-- Identify a numbered grid label with its actual value in the sampled grid. -/
noncomputable def sampledGridEquiv {F : Type*} {N : ℕ} (draw : OrderedSample F N) :
    Fin N ≃ ↥(sampleGrid draw) :=
  Equiv.ofBijective (fun i => ⟨draw.2 i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => draw.2.injective (congrArg (fun z : ↥(sampleGrid draw) => z.val) h),
      fun z => by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp z.property
        exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem sampledGridEquiv_apply_val {F : Type*} {N : ℕ} (draw : OrderedSample F N)
    (i : Fin N) : (sampledGridEquiv draw i).val = draw.2 i := rfl

/-- The counted profiles whose canonical tuple is a zero of the source. -/
noncomputable def solutionProfiles {F : Type*} [Field F] {N r : ℕ}
    (draw : OrderedSample F N) (source : MvPolynomial (Fin r) F) :
    Finset (CountedGridProfile N r) := by
  classical
  exact Finset.univ.filter fun p => MvPolynomial.eval (draw.2 ∘ p.representative) source = 0

/-- For a symmetric source, the union of supports being counted is exactly
the paper's solution projection after mapping the labels back to the field. -/
theorem solutionProjection_eq_solutionProfiles {F : Type*} [Field F] [DecidableEq F] {N r : ℕ}
    (hr : 0 < r) (draw : OrderedSample F N) (source : MvPolynomial (Fin r) F)
    (symmetric : ∀ (x : Fin r → F) (e : Equiv.Perm (Fin r)),
      MvPolynomial.eval (x ∘ e) source = 0 ↔ MvPolynomial.eval x source = 0) :
    solutionProjection (sampleGrid draw) source =
      ((solutionProfiles draw source).biUnion CountedGridProfile.support).map draw.2 := by
  classical
  ext b
  simp only [solutionProjection, Finset.mem_filter, solutionProfiles, Finset.mem_map,
    Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, x, hx, l, rfl⟩
    let code : Fin r → Fin N := fun i => (sampledGridEquiv draw).symm (x i)
    have hdecode (i : Fin r) : draw.2 (code i) = (x i).val := by
      change (sampledGridEquiv draw ((sampledGridEquiv draw).symm (x i))).val = (x i).val
      rw [Equiv.apply_symm_apply]
    obtain ⟨p, e, he⟩ := CountedGridProfile.exists_permutation_of_representative hr code
    have hrep : MvPolynomial.eval (draw.2 ∘ p.representative) source = 0 := by
      have hx' : MvPolynomial.eval (draw.2 ∘ code) source = 0 := by
        exact (congrArg (fun v => MvPolynomial.eval v source) (funext hdecode)).trans hx
      rw [he] at hx'
      exact (symmetric (draw.2 ∘ p.representative) e).mp hx'
    refine ⟨code l, ⟨p, hrep, ?_⟩, hdecode l⟩
    rw [he]
    exact p.representative_mem_support (e l)
  · rintro ⟨i, ⟨p, hp, hi⟩, hval⟩
    have hgrid : b ∈ sampleGrid draw := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hval⟩
    obtain ⟨l, hl⟩ := (p.mem_support_iff_exists_representative i).mp hi
    refine ⟨hgrid, sampledGridEquiv draw ∘ p.representative, hp, l, ?_⟩
    exact (congrArg draw.2 hl).trans hval


/-- Evaluate the source on a support tuple with its prescribed multiplicities. -/
def evaluateProfile {F : Type*} [Field F] {N r : ℕ} (p : CountedGridProfile N r)
    (labels : Fin (r - p.1.val) → F) (source : MvPolynomial (Fin r) F) : F :=
  MvPolynomial.eval (fun i => labels (Fin.cast p.2.2.property (p.2.2.val.index i))) source

theorem mem_solutionProfiles_iff {F : Type*} [Field F] {N r : ℕ}
    (draw : OrderedSample F N) (sourceAt : F → MvPolynomial (Fin r) F)
    (p : CountedGridProfile N r) :
    p ∈ solutionProfiles draw (sourceAt draw.1) ↔
      evaluateProfile p (restrictSample p.select draw).2
        (sourceAt (restrictSample p.select draw).1) = 0 := by
  classical
  rw [solutionProfiles, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The exact projection bound reduces to the per-profile zero bound
on the smaller without-replacement sample. -/
theorem solutionProjectionTailBoundedDensity {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (r C : ℕ) (hr : 5 ≤ r) (hC : C ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * Fintype.card F)
    (sourceAt : F → MvPolynomial (Fin r) F)
    (symmetric : ∀ (t : F) (x : Fin r → F) (e : Equiv.Perm (Fin r)),
      MvPolynomial.eval (x ∘ e) (sourceAt t) = 0 ↔ MvPolynomial.eval x (sourceAt t) = 0)
    (perProfile : ∀ p : CountedGridProfile (paperGridSize r) r,
      uniformProbability (fun sample : OrderedSample F (r - p.1.val) =>
        evaluateProfile p sample.2 (sourceAt sample.1) = 0) ≤
          (6 / (Fintype.card F : ℚ)) * 2 ^ p.1.val) :
    uniformProbability (fun draw : OrderedSample F (paperGridSize r) =>
      r ^ 4 ≤ (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card)
        ≤ 12 * (C : ℚ) / (r : ℚ) ^ 3 := by
  have hrp : 0 < r := by omega
  obtain ⟨_, hgrid, _, _⟩ := paperDensityGuards (Fintype.card F) r C hr hC density
  have hcard : 0 < Fintype.card (OrderedSample F (paperGridSize r)) := by
    rw [card_orderedSample]
    apply Nat.mul_pos Fintype.card_pos
    exact Nat.pos_of_ne_zero (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr hgrid))
  have : Nonempty (OrderedSample F (paperGridSize r)) := Fintype.card_pos_iff.mp hcard
  have hc (draw : OrderedSample F (paperGridSize r)) :
      (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card =
        ((solutionProfiles draw (sourceAt draw.1)).biUnion CountedGridProfile.support).card := by
    rw [solutionProjection_eq_solutionProfiles hrp draw (sourceAt draw.1) (symmetric draw.1),
      Finset.card_map]
  have hlocal (p : CountedGridProfile (paperGridSize r) r) :
      uniformProbability (fun draw : OrderedSample F (paperGridSize r) =>
        p ∈ solutionProfiles draw (sourceAt draw.1)) ≤
          (6 / (Fintype.card F : ℚ)) * 2 ^ p.1.val := by
    have hevent : (fun draw : OrderedSample F (paperGridSize r) =>
        p ∈ solutionProfiles draw (sourceAt draw.1)) =
        ((fun sample : OrderedSample F (r - p.1.val) =>
          evaluateProfile p sample.2 (sourceAt sample.1) = 0) ∘ restrictSample p.select) :=
      funext fun draw => propext (mem_solutionProfiles_iff draw sourceAt p)
    rw [hevent, restrictionProbability p.select hgrid]
    exact perProfile p
  have hevent : (fun draw : OrderedSample F (paperGridSize r) =>
      r ^ 4 ≤ (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card) =
      (fun draw : OrderedSample F (paperGridSize r) =>
        r ^ 4 ≤ ((solutionProfiles draw (sourceAt draw.1)).biUnion
          CountedGridProfile.support).card) :=
    funext fun draw => propext (by rw [hc draw])
  rw [hevent]
  exact paperProjectionTailBoundedDensity (Fintype.card F) r C hr hC density
    (fun draw => solutionProfiles draw (sourceAt draw.1)) hlocal


namespace CountedGridProfile

variable {N r : ℕ}

/-- The coordinate of a support label paired with the number of its copy
is equivalent to an original tuple position. -/
def positionEquiv (p : CountedGridProfile N r) :
    (Σ j : Fin (r - p.1.val), Fin (p.multiplicities j)) ≃ Fin r :=
  (Equiv.sigmaCongr (finCongr p.2.2.property.symm)
    (fun _ => Equiv.refl _)).trans p.2.2.val.blocksFinEquiv

theorem rank_positionEquiv (p : CountedGridProfile N r)
    (j : Fin (r - p.1.val)) (i : Fin (p.multiplicities j)) :
    Fin.cast p.2.2.property (p.2.2.val.index (p.positionEquiv ⟨j, i⟩)) = j := by
  change Fin.cast p.2.2.property (p.2.2.val.index
    (p.2.2.val.embedding (Fin.cast p.2.2.property.symm j) i)) = j
  have h := p.2.2.val.index_embedding (Fin.cast p.2.2.property.symm j)
    (show Fin (p.2.2.val.blocksFun (Fin.cast p.2.2.property.symm j)) from i)
  exact (congrArg (Fin.cast p.2.2.property) h).trans (Fin.ext rfl)

/-- Group signed occurrences into their exact multiplicity blocks. -/
theorem groupSignedSum {G : Type*} [AddCommGroup G] (p : CountedGridProfile N r)
    (point : Fin (r - p.1.val) → G) (weight : Fin r → ℤ) :
    (∑ i : Fin r, weight i • point (Fin.cast p.2.2.property (p.2.2.val.index i))) =
      ∑ j, (∑ i : Fin (p.multiplicities j), weight (p.positionEquiv ⟨j, i⟩)) • point j := by
  rw [← p.positionEquiv.sum_comp
    (fun i : Fin r => weight i • point (Fin.cast p.2.2.property (p.2.2.val.index i))),
    Fintype.sum_sigma]
  simp only [rank_positionEquiv, Finset.sum_smul]

/-- Arbitrarily choosing a sign at every tuple position is equivalent to
arbitrarily choosing the signs independently inside each multiplicity block. -/
theorem existsSignedSum_iff_blockSigns {G : Type*} [AddCommGroup G]
    (p : CountedGridProfile N r) (point : Fin (r - p.1.val) → G) (T : G) :
    (∃ sign : Fin r → Bool,
      (∑ i : Fin r, (if sign i then (1 : ℤ) else -1) •
        point (Fin.cast p.2.2.property (p.2.2.val.index i))) = T) ↔
    (∃ sign : ∀ j, Fin (p.multiplicities j) → Bool,
      (∑ j, (∑ i : Fin (p.multiplicities j), if sign j i then (1 : ℤ) else -1) • point j) = T) := by
  constructor
  · rintro ⟨sign, hsum⟩
    refine ⟨fun j i => sign (p.positionEquiv ⟨j, i⟩), ?_⟩
    exact (p.groupSignedSum point _).symm.trans hsum
  · rintro ⟨sign, hsum⟩
    let combined : Fin r → Bool := fun i =>
      sign (p.positionEquiv.symm i).1 (p.positionEquiv.symm i).2
    refine ⟨combined, ?_⟩
    rw [p.groupSignedSum]
    have hc (j : Fin (r - p.1.val)) (i : Fin (p.multiplicities j)) :
        combined (p.positionEquiv ⟨j, i⟩) = sign j i :=
      congrArg (fun w : Σ j : Fin (r - p.1.val), Fin (p.multiplicities j) => sign w.1 w.2)
        (p.positionEquiv.symm_apply_apply ⟨j, i⟩)
    simpa only [hc] using hsum

end CountedGridProfile


/-- A lifted-point sum is unchanged by permuting the labelled coordinates. -/
theorem liftedAbscissaSum_comp_iff {G L : Type*} [AddCommGroup G] {r : ℕ}
    (abscissa : G → L) (x : Fin r → L) (t : L) (e : Equiv.Perm (Fin r)) :
    (∃ P : Fin r → G, (∀ i, abscissa (P i) = (x ∘ e) i) ∧ abscissa (∑ i, P i) = t) ↔
    (∃ P : Fin r → G, (∀ i, abscissa (P i) = x i) ∧ abscissa (∑ i, P i) = t) := by
  constructor
  · rintro ⟨P, hP, hsum⟩
    refine ⟨P ∘ e.symm, ?_, ?_⟩
    · intro i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hP (e.symm i)
    · exact (congrArg abscissa (Equiv.sum_comp e.symm P)).trans hsum
  · rintro ⟨P, hP, hsum⟩
    refine ⟨P ∘ e, fun i => hP (e i), ?_⟩
    exact (congrArg abscissa (Equiv.sum_comp e P)).trans hsum

/-- A source characterized by lifts with a prescribed sum abscissa
satisfies the zero-set symmetry needed by the projection argument. -/
theorem evaluationZeroPermutationInvariant_of_lifts {F G L : Type*} [Field F] [AddCommGroup G]
    {r : ℕ} (sourceAt : F → MvPolynomial (Fin r) F) (abscissa : G → L) (encode : F → L)
    (sourceSpec : ∀ (t : F) (x : Fin r → F), MvPolynomial.eval x (sourceAt t) = 0 ↔
      ∃ P : Fin r → G, (∀ i, abscissa (P i) = encode (x i)) ∧ abscissa (∑ i, P i) = encode t)
    (t : F) (x : Fin r → F) (e : Equiv.Perm (Fin r)) :
    MvPolynomial.eval (x ∘ e) (sourceAt t) = 0 ↔ MvPolynomial.eval x (sourceAt t) = 0 := by
  rw [sourceSpec, sourceSpec]
  exact liftedAbscissaSum_comp_iff abscissa (encode ∘ x) (encode t) e


private def blockSignSum {n : ℕ} (sign : Fin n → Bool) : ℤ :=
  ∑ i, if sign i then (1 : ℤ) else -1

private theorem blockSignSum_flip {n : ℕ} (sign : Fin n → Bool) :
    blockSignSum (fun i => !(sign i)) = -blockSignSum sign := by
  unfold blockSignSum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases h : sign i <;> simp [h]

private theorem existsSigns_of_magnitude {n a : ℕ} (ha : a ∈ signedMagnitudes n) (orientation : Bool) :
    ∃ sign : Fin n → Bool, blockSignSum sign = if orientation then (a : ℤ) else -(a : ℤ) := by
  unfold signedMagnitudes at ha
  obtain ⟨sign, _, hsign⟩ := Finset.mem_image.mp ha
  have habs : (a : ℤ) = |blockSignSum sign| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hsign.symm
  by_cases h : 0 ≤ blockSignSum sign
  · cases orientation with
    | false =>
        exact ⟨fun i => !(sign i), by simp [blockSignSum_flip, habs, abs_of_nonneg h]⟩
    | true => exact ⟨sign, by simp [habs, abs_of_nonneg h]⟩
  · have h' : blockSignSum sign ≤ 0 := le_of_lt (lt_of_not_ge h)
    cases orientation with
    | false => exact ⟨sign, by simp [habs, abs_of_nonpos h']⟩
    | true =>
        exact ⟨fun i => !(sign i), by simp [blockSignSum_flip, habs, abs_of_nonpos h']⟩

/-- The signed-lift equation for a profile is equivalent to one equation
with the counted magnitudes and a single choice of lift sign per label. -/
theorem CountedGridProfile.existsSignedSum_iff_magnitudeLifts {G : Type*} [AddCommGroup G]
    {N r : ℕ} (p : CountedGridProfile N r) (point : Fin (r - p.1.val) → G) (T : G) :
    (∃ sign : Fin r → Bool,
      (∑ i : Fin r, (if sign i then (1 : ℤ) else -1) •
        point (Fin.cast p.2.2.property (p.2.2.val.index i))) = T) ↔
    (∃ a : ∀ j, ↥(signedMagnitudes (p.multiplicities j)),
      ∃ orientation : Fin (r - p.1.val) → Bool,
        (∑ j, ((a j).val : ℤ) • (if orientation j then point j else -point j)) = T) := by
  classical
  rw [p.existsSignedSum_iff_blockSigns]
  constructor
  · rintro ⟨sign, h⟩
    let w : Fin (r - p.1.val) → ℤ := fun j => blockSignSum (sign j)
    let a : ∀ j, ↥(signedMagnitudes (p.multiplicities j)) := fun j =>
      ⟨(w j).natAbs, Finset.mem_image.mpr ⟨sign j, Finset.mem_univ _, rfl⟩⟩
    let orientation : Fin (r - p.1.val) → Bool := fun j => decide (0 ≤ w j)
    refine ⟨a, orientation, ?_⟩
    have hweight (j : Fin (r - p.1.val)) :
        ((a j).val : ℤ) • (if orientation j then point j else -point j) = w j • point j := by
      change ((w j).natAbs : ℤ) • (if decide (0 ≤ w j) then point j else -point j) = _
      rw [Int.natCast_natAbs]
      by_cases hnonneg : 0 ≤ w j
      · simp [hnonneg, abs_of_nonneg hnonneg]
      · have hnonpos : w j ≤ 0 := le_of_lt (lt_of_not_ge hnonneg)
        simp [hnonneg, abs_of_nonpos hnonpos]
    simp_rw [hweight]
    exact h
  · rintro ⟨a, orientation, h⟩
    choose sign hsign using fun j => existsSigns_of_magnitude (a j).property (orientation j)
    refine ⟨sign, ?_⟩
    change (∑ j, blockSignSum (sign j) • point j) = T
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsign]
    cases orientation j <;> simp


/-- The representative uses each selected label exactly the prescribed
number of times. -/
theorem CountedGridProfile.representativeMultiplicity {N r : ℕ}
    (p : CountedGridProfile N r) (j : Fin (r - p.1.val)) :
    Nat.card {i : Fin r // p.representative i = p.select j} = p.multiplicities j := by
  let e : {v : (Σ i : Fin (r - p.1.val), Fin (p.multiplicities i)) // v.1 = j} ≃
      {i : Fin r // p.representative i = p.select j} :=
    Equiv.subtypeEquiv p.positionEquiv (fun ⟨i, k⟩ => by
      change i = j ↔ p.select (Fin.cast p.2.2.property
        (p.2.2.val.index (p.positionEquiv ⟨i, k⟩))) = p.select j
      rw [p.rank_positionEquiv]
      exact ⟨fun h => congrArg p.select h, fun h => p.select.injective h⟩)
  rw [← Nat.card_congr e, Nat.card_congr (Equiv.sigmaSubtype j), Nat.card_fin]

/-- Reduces the paper's actual solution-projection failure rate to a
point-count estimate for each magnitude vector of each profile. -/
theorem solutionProjectionTailBoundedDensity_of_magnitudeEvents {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (r C : ℕ) (hr : 5 ≤ r) (hC : C ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * Fintype.card F)
    (sourceAt : F → MvPolynomial (Fin r) F)
    (symmetric : ∀ (t : F) (x : Fin r → F) (e : Equiv.Perm (Fin r)),
      MvPolynomial.eval (x ∘ e) (sourceAt t) = 0 ↔ MvPolynomial.eval x (sourceAt t) = 0)
    (E : ∀ p : CountedGridProfile (paperGridSize r) r,
      (∀ j, ↥(signedMagnitudes (p.multiplicities j))) → OrderedSample F (r - p.1.val) → Prop)
    (events : ∀ p : CountedGridProfile (paperGridSize r) r,
      ∀ sample : OrderedSample F (r - p.1.val),
        evaluateProfile p sample.2 (sourceAt sample.1) = 0 ↔ ∃ a, E p a sample)
    (hgeo : ∀ (p : CountedGridProfile (paperGridSize r) r) a,
      Nat.card {sample // E p a sample} ≤
        2 * paperHasseUpper (Fintype.card F) ^ (r - p.1.val) +
        2 ^ ((r - p.1.val) + 1) * r ^ 2 * paperHasseUpper (Fintype.card F) ^ (r - p.1.val - 1)) :
    uniformProbability (fun draw : OrderedSample F (paperGridSize r) =>
      r ^ 4 ≤ (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card)
        ≤ 12 * (C : ℚ) / (r : ℚ) ^ 3 := by
  apply solutionProjectionTailBoundedDensity r C hr hC density sourceAt symmetric
  intro p
  have hk : p.1.val < r := p.1.isLt
  have hselect : 0 < r - p.1.val := by omega
  have hcanc : r - (r - p.1.val) = p.1.val := by omega
  obtain ⟨hgrid, _, _⟩ :=
    paperProfileNumericGuards (Fintype.card F) r C (r - p.1.val) hr hC (Nat.sub_le _ _) density
  let profileEvent : OrderedSample F (r - p.1.val) → Prop := fun sample => ∃ a, E p a sample
  have hevents : (fun sample : OrderedSample F (r - p.1.val) =>
      evaluateProfile p sample.2 (sourceAt sample.1) = 0) = profileEvent :=
    funext fun sample => propext (events p sample)
  rw [hevents, ← restrictionProbability (CountedGridProfile.select p) hgrid profileEvent]
  have hb := paperProfileProbabilityInOriginalLaw (CountedGridProfile.select p) hr hC density
    hselect (Nat.sub_le _ _) (CountedGridProfile.multiplicities p)
    (CountedGridProfile.multiplicities_pos p) (CountedGridProfile.sum_multiplicities p)
    (E p) (hgeo p)
  simpa only [hcanc, profileEvent, Function.comp_def] using hb

end SemaevLastFall
