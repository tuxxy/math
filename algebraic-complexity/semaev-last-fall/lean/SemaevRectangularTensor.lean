module

public import SemaevRectangularSlice
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-! The retained box as the tensor of bounded univariate chart maps. -/

@[expose] public noncomputable section

namespace SemaevLastFall.RectangularTensor

open SemaevGeometry Module PiTensorProduct Polynomial
open scoped TensorProduct Classical

variable {F σ : Type*} [Field F] [Fintype σ] [DecidableEq F]

abbrev Bounded (F : Type*) [Field F] (a : ℕ) := Polynomial.degreeLT F (a+1)

omit [DecidableEq F] in
private theorem natDegree_le_of_bounded {a : ℕ} (p : Bounded F a) : p.val.natDegree ≤ a := by
  have member : (p : Polynomial F) ∈ Polynomial.degreeLT F (a+1) := p.property
  rw [Polynomial.degreeLT_succ_eq_degreeLE] at member
  exact Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp member)

/-- The bounded monomials are the argument vectors for the Serre pairings. -/
def monomial (a j : ℕ) (hj : j ≤ a) : Bounded F a :=
  ⟨Polynomial.X ^ j, by
    change (Polynomial.X ^ j : Polynomial F) ∈ Polynomial.degreeLT F (a+1)
    rw [Polynomial.degreeLT_succ_eq_degreeLE]
    exact Polynomial.mem_degreeLE.mpr
      (Polynomial.natDegree_le_iff_degree_le.mp ((Polynomial.natDegree_X_pow_le j).trans hj))⟩

/-- Multiplication by a bounded monomial with the sharp degree cutoffs. -/
def multiply (a d e : ℕ) (he : e ≤ d) : Bounded F a →ₗ[F] Bounded F (a+d) where
  toFun p := ⟨Polynomial.X ^ e * p.val, by
    change Polynomial.X ^ e * p.val ∈ Polynomial.degreeLT F (a+d+1)
    rw [Polynomial.degreeLT_succ_eq_degreeLE]
    apply Polynomial.mem_degreeLE.mpr
    apply Polynomial.natDegree_le_iff_degree_le.mp
    exact (Polynomial.natDegree_mul_le_of_le
      ((Polynomial.natDegree_X_pow_le e).trans he) (natDegree_le_of_bounded p)).trans_eq (Nat.add_comm d a)⟩
  map_add' p q := by ext; simp [mul_add]
  map_smul' x p := by ext; simp

/-- The grid pairing with a multiplier monomial, as a bounded dual vector. -/
def moment (g : Polynomial F) (a e : ℕ) : Dual F (Bounded F a) :=
  (gridPairAgainst g (Polynomial.X ^ e)).comp (Polynomial.degreeLT F (a+1)).subtype

omit [DecidableEq F] in
private theorem moment_multiply_monomial (g : Polynomial F) (a d x e j : ℕ)
    (he : e ≤ d) (hj : j ≤ a) :
    ((multiply (F := F) a d e he).dualMap (moment g (a+d) x)) (monomial a j hj) =
      gridPair g (Polynomial.X ^ x) (Polynomial.X ^ (e+j)) := by
  change gridPair g (Polynomial.X ^ e * Polynomial.X ^ j) (Polynomial.X ^ x) = _
  rw [← pow_add, gridPair, gridPair, mul_comm]

/-- The angular factors are contravariant and the untested coefficients remain polynomials. -/
abbrev Coefficients (F : Type*) [Field F] (selected tested : Finset σ) (a : ℕ) :=
  (⨂[F] _ : SliceAngular tested, Dual F (Bounded F a)) ⊗[F] MvPolynomial (SliceExterior selected) F

/-- A normal input row is a sum of pure angular dual tensors with exterior coefficients. -/
def input (g : Polynomial F) (q : MvPolynomial σ F) (selected tested : Finset σ) (cutoff a : ℕ) :
    Coefficients F selected tested a :=
  ∑ u ∈ q.support.filter (onMultiplierSlice selected tested cutoff),
    tprod F (fun i : SliceAngular tested => moment g a (u i)) ⊗ₜ sliceExteriorTerm selected q u

/-- Multiplication by the frozen face as a finite sum of tensor products of factor maps. -/
def sourceMap (p : MvPolynomial σ F) (selected tested : Finset σ) (a d : ℕ)
    (fits : ∀ v ∈ p.support, ∀ i : SliceAngular tested, v i ≤ d) :
    Coefficients F selected tested (a+d) →ₗ[F] Coefficients F selected tested a :=
  ∑ v ∈ (p.support.filter (onFrozenSourceFace selected tested d)).attach,
    TensorProduct.map (PiTensorProduct.map (fun i : SliceAngular tested =>
      (multiply (F := F) a d (v.val i) (fits v.val (Finset.mem_filter.mp v.property).1 i)).dualMap))
      (LinearMap.mulLeft F (sliceExteriorTerm selected p v.val))

/-- Evaluate in the angular factors, retaining the entire exterior polynomial. -/
def read (selected tested : Finset σ) (a : ℕ) (j : SliceAngular tested → ℕ)
    (hj : ∀ i, j i ≤ a) : Coefficients F selected tested a →ₗ[F] MvPolynomial (SliceExterior selected) F :=
  (TensorProduct.lid F _).toLinearMap.comp <| TensorProduct.map
    (PiTensorProduct.lift <| (MultilinearMap.mkPiAlgebra F (SliceAngular tested) F).compLinearMap
      (fun i => (Module.Dual.eval F (Bounded F a)) (monomial a (j i) (hj i)))) LinearMap.id

omit [Fintype σ] [DecidableEq F] in
private theorem read_tprod (selected tested : Finset σ) (a : ℕ) (j : SliceAngular tested → ℕ)
    (hj : ∀ i, j i ≤ a) (p : MvPolynomial (SliceExterior selected) F)
    (v : SliceAngular tested → Dual F (Bounded F a)) :
    read selected tested a j hj (tprod F v ⊗ₜ p) =
      (∏ i : SliceAngular tested, v i (monomial a (j i) (hj i))) • p := by
  simp [read, MultilinearMap.mkPiAlgebra_apply]

omit [Fintype σ] [DecidableEq F] in
private theorem gridPair_exterior (grid : Finset F) (selected : Finset σ) (e j : ℕ) :
    gridPair (sliceMonicGrid grid selected) (Polynomial.X ^ e) (Polynomial.X ^ j) =
      MvPolynomial.C (gridPair (∏ x ∈ grid, (Polynomial.X - Polynomial.C x))
        (Polynomial.X ^ e) (Polynomial.X ^ j)) := by
  let g : Polynomial F := ∏ x ∈ grid, (Polynomial.X - Polynomial.C x)
  have monic : g.Monic := Polynomial.monic_prod_X_sub_C id grid
  let C : F →+* MvPolynomial (SliceExterior selected) F := MvPolynomial.C
  change gridPair (g.map C) _ _ = _
  have E : (Polynomial.X ^ e : F[X]).map C = Polynomial.X ^ e := by
    simp only [Polynomial.map_pow, Polynomial.map_X]
  have J : (Polynomial.X ^ j : F[X]).map C = Polynomial.X ^ j := by
    simp only [Polynomial.map_pow, Polynomial.map_X]
  rw [← E, ← J, gridPair, ← Polynomial.map_mul, ← Polynomial.map_modByMonic C monic,
    Polynomial.coeff_map, Polynomial.natDegree_map_eq_of_injective
      (MvPolynomial.C_injective (SliceExterior selected) F)]
  rfl

omit [DecidableEq F] in
/-- The actual rectangular readout is the matrix coordinate of the bounded tensor map. -/
theorem sourceMap_read (grid : Finset F) (q p : MvPolynomial σ F)
    (selected tested : Finset σ) (cutoff a d : ℕ)
    (fits : ∀ v ∈ p.support, ∀ i : SliceAngular tested, v i ≤ d)
    (j : SliceAngular tested → ℕ) (hj : ∀ i, j i ≤ a) :
    read selected tested a j hj
      (sourceMap p selected tested a d fits
        (input (∏ x ∈ grid, (Polynomial.X - Polynomial.C x)) q selected tested cutoff (a+d))) =
      retainedBoxDualRead grid q p selected tested cutoff d j := by
  classical
  let g : Polynomial F := ∏ x ∈ grid, (Polynomial.X - Polynomial.C x)
  let S := p.support.filter (onFrozenSourceFace selected tested d)
  simp only [sourceMap, input, LinearMap.sum_apply, map_sum, TensorProduct.map_tmul,
    PiTensorProduct.map_tprod, LinearMap.mulLeft_apply, read_tprod, moment_multiply_monomial]
  rw [retainedBoxDualRead, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_attach S]
  apply Finset.sum_congr rfl
  intro v hv
  simp_rw [gridPair_exterior]
  rw [MvPolynomial.smul_eq_C_mul, map_prod]
  ring

omit [DecidableEq F] in
/-- The pairing tensor is nonzero whenever a bounded normal row has a term on
its retained slice. This rules out losing the input before the divisor test. -/
theorem input_ne_zero (grid : Finset F) (q : MvPolynomial σ F) (selected tested : Finset σ)
    (cutoff a : ℕ) (room : cutoff+1 < grid.card)
    (width : grid.card-(cutoff+1) ≤ a+1) (normal : ∀ i, q.degreeOf i < grid.card)
    (nonempty : (q.support.filter (onMultiplierSlice selected tested cutoff)).Nonempty) :
    input (∏ x ∈ grid, (Polynomial.X - Polynomial.C x)) q selected tested cutoff a ≠ 0 := by
  classical
  let g := sliceMonicGrid grid selected
  let terms := q.support.filter (onMultiplierSlice selected tested cutoff)
  have hg : g.Monic := sliceMonicGrid_monic grid selected
  have deg : g.natDegree = grid.card := sliceMonicGrid_natDegree grid selected
  have hroom : cutoff+1 < g.natDegree := deg ▸ room
  have hg₁ : g ≠ 1 := by
    intro h
    simp [h] at hroom
  let A := angularRemainderCoeffs g terms (fun (u : σ →₀ ℕ) (i : SliceAngular tested) => u i)
    (sliceExteriorTerm selected q)
  intro zero
  have read_zero (j : SliceAngular tested → ℕ) (hj : ∀ i, j i < g.natDegree-(cutoff+1)) :
      rectangleMoment g A j = 0 := by
    have fit (i : SliceAngular tested) : j i ≤ a := by have := hj i; omega
    have hz := congrArg (read selected tested a j fit) zero
    rw [map_zero, input, map_sum] at hz
    simp only [read_tprod, moment, LinearMap.comp_apply] at hz
    rw [show rectangleMoment g A j = _ from
      rectangleMoment_angularRemainderCoeffs g hg hg₁ terms _ _ j]
    rw [← hz]
    refine Finset.sum_congr rfl fun u _ => ?_
    change sliceExteriorTerm selected q u * (∏ i : SliceAngular tested,
      gridPair (sliceMonicGrid grid selected) (Polynomial.X ^ u i) (Polynomial.X ^ j i)) =
        (∏ i : SliceAngular tested, gridPair
          (∏ x ∈ grid, (Polynomial.X - Polynomial.C x)) (Polynomial.X ^ j i) (Polynomial.X ^ u i)) •
        sliceExteriorTerm selected q u
    simp_rw [gridPair_exterior]
    rw [← map_prod, MvPolynomial.smul_eq_C_mul, mul_comm (sliceExteriorTerm selected q u)]
    congr 1
    apply congrArg (fun y : F => (MvPolynomial.C y : MvPolynomial (SliceExterior selected) F))
    apply Finset.prod_congr rfl
    intro i _
    unfold gridPair
    rw [mul_comm]
  have array_zero := (rectangleMoment_vanishes_iff g hg A hroom).mp read_zero
  obtain ⟨u, hu⟩ := nonempty
  have active := (Finset.mem_filter.mp hu).2
  let index : SliceAngular tested → Fin g.natDegree := fun i => ⟨u i,
    (MvPolynomial.le_degreeOf_of_mem_support (i : σ) (Finset.mem_filter.mp hu).1).trans_lt
      (deg ▸ normal i)⟩
  have high (i : SliceAngular tested) : cutoff+1 ≤ (index i).val :=
    (Finset.mem_filter.mp (active.1 i.property)).2
  let exterior := sliceExteriorExponent selected u
  have product (v : σ →₀ ℕ) (hv : v ∈ terms) :
      (∏ i : SliceAngular tested, ((Polynomial.X ^ v i) %ₘ g).coeff (index i).val) =
        (if ∀ i : SliceAngular tested, u i = v i then 1 else 0) := by
    have noreduce (i : SliceAngular tested) : (Polynomial.X ^ v i) %ₘ g = Polynomial.X ^ v i := by
      refine (Polynomial.modByMonic_eq_self_iff hg).mpr ?_
      have bound := (MvPolynomial.le_degreeOf_of_mem_support (i : σ) (Finset.mem_filter.mp hv).1).trans_lt
        (deg ▸ normal i)
      rw [Polynomial.degree_eq_natDegree hg.ne_zero]
      exact lt_of_le_of_lt (Polynomial.degree_X_pow_le _) (by exact_mod_cast bound)
    simp_rw [noreduce, Polynomial.coeff_X_pow]
    by_cases agrees : ∀ i : SliceAngular tested, u i = v i
    · simp [index, agrees]
    · have h := agrees
      push Not at h
      obtain ⟨i, hi⟩ := h
      rw [ite_eq_right agrees, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [index, hi])]
  have reconstruct (v : σ →₀ ℕ) (hv : v ∈ terms) (sameAngular : ∀ i : SliceAngular tested, u i = v i)
      (sameExterior : sliceExteriorExponent selected v = exterior) : v = u := by
    ext i
    by_cases angular : i ∈ tested
    · exact ((sameAngular ⟨i, angular⟩).symm)
    · by_cases outside : i ∉ selected
      · exact congrArg (fun e : SliceExterior selected →₀ ℕ => e ⟨i, outside⟩) sameExterior
      · exact ((Finset.mem_filter.mp hv).2.2.1 i (not_not.mp outside) angular).trans
          (active.2.1 i (not_not.mp outside) angular).symm
  have zero_coeff := congrArg (fun z : MvPolynomial (SliceExterior selected) F => z.coeff exterior)
    (array_zero index high)
  have coeff_zero : (0 : MvPolynomial (SliceExterior selected) F).coeff exterior = 0 := by simp
  simp only [A, angularRemainderCoeffs, coeff_zero, MvPolynomial.coeff_sum] at zero_coeff
  rw [Finset.sum_eq_single u] at zero_coeff
  · have hcoeff : (sliceExteriorTerm selected q u).coeff exterior = q.coeff u := by
      simp [sliceExteriorTerm, exterior]
    rw [product u hu, ite_eq_left (fun _ => rfl), mul_one, hcoeff] at zero_coeff
    exact (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hu).1) zero_coeff
  · intro v hv hne
    rw [product v hv]
    split
    · rename_i equal
      rw [mul_one]
      have different : sliceExteriorExponent selected v ≠ exterior :=
        fun same => hne (reconstruct v hv equal same)
      simp [sliceExteriorTerm, MvPolynomial.coeff_monomial, different]
    · simp
  · exact fun h => (h hu).elim

omit [Fintype σ] [DecidableEq F] in
private theorem basis_eq_monomial (a : ℕ) (j : Fin (a+1)) :
    (Polynomial.degreeLT.basis F (a+1)) j = monomial a j (by omega) := by
  apply Subtype.ext
  simp [monomial]

omit [Fintype σ] [DecidableEq F] in
/-- Bounded monomial reads separate output tensors. -/
theorem eq_zero_of_read_eq_zero (selected tested : Finset σ) (a : ℕ)
    (x : Coefficients F selected tested a)
    (vanish : ∀ (j : SliceAngular tested → ℕ) (hj : ∀ i, j i ≤ a),
      read selected tested a j hj x = 0) : x = 0 := by
  classical
  let d := (Polynomial.degreeLT.basis F (a+1)).dualBasis
  let b := Basis.piTensorProduct (fun _ : SliceAngular tested => d)
  let c := MvPolynomial.basisMonomials (SliceExterior selected) F
  let basis := b.tensorProduct c
  apply basis.repr.injective
  ext ⟨j, e⟩
  let hj : ∀ i : SliceAngular tested, (j i : ℕ) ≤ a := fun i => Nat.le_of_lt_succ (j i).isLt
  let L := (MvPolynomial.lcoeff (R := F) e).comp (read selected tested a (fun i => (j i : ℕ)) hj)
  have coord : L = basis.coord (j,e) := by
    apply basis.ext
    rintro ⟨j', e'⟩
    rw [Basis.coord_apply, Basis.repr_self_apply]
    simp only [basis, b, Basis.tensorProduct_apply, Basis.piTensorProduct_apply, L,
      LinearMap.comp_apply, read_tprod, ← basis_eq_monomial, map_smul,
      MvPolynomial.lcoeff_apply, c, MvPolynomial.coe_basisMonomials]
    change (∏ i : SliceAngular tested, d (j' i) ((Polynomial.degreeLT.basis F (a+1)) (j i))) •
      ((MvPolynomial.monomial e') (1 : F)).coeff e = _
    simp only [d, Basis.dualBasis_apply_self, Fintype.prod_ite_zero, Finset.prod_const_one,
      smul_eq_mul, MvPolynomial.coeff_monomial]
    by_cases hj' : j' = j
    · subst j'
      simp
    · have nope : ¬ ∀ i, j i = j' i := fun h => hj' (funext h).symm
      rw [ite_eq_right nope, zero_mul,
        ite_eq_right (fun h => hj' (congrArg Prod.fst h))]
  have h := LinearMap.congr_fun coord x
  change MvPolynomial.lcoeff F e (read selected tested a (fun i => (j i : ℕ)) hj x) = _ at h
  rw [vanish _ hj, map_zero] at h
  simpa using h.symm

/-- Include the exterior polynomials of individual degree at most `b`. -/
def exteriorInclusion (selected tested : Finset σ) (a b : ℕ) :
    ((⨂[F] _ : SliceAngular tested, Dual F (Bounded F a)) ⊗[F]
      (MvPolynomial.restrictDegree (SliceExterior selected) F b)) →ₗ[F]
    Coefficients F selected tested a :=
  TensorProduct.map LinearMap.id (MvPolynomial.restrictDegree (SliceExterior selected) F b).subtype

omit [DecidableEq F] in
/-- The actual input row obeys the exterior degree bound of the paper. -/
theorem input_mem_exteriorRange (g : Polynomial F) (q : MvPolynomial σ F)
    (selected tested : Finset σ) (included : tested ⊆ selected) (cutoff a : ℕ) :
    input g q selected tested cutoff a ∈ LinearMap.range (exteriorInclusion selected tested a cutoff) := by
  classical
  let terms := q.support.filter (onMultiplierSlice selected tested cutoff)
  have termBound (u : terms) :
      sliceExteriorTerm selected q u.val ∈ MvPolynomial.restrictDegree (SliceExterior selected) F cutoff := by
    apply (MvPolynomial.mem_restrictDegree (SliceExterior selected) (sliceExteriorTerm selected q u.val) cutoff).mpr
    intro e he i
    have eq : sliceExteriorExponent selected u.val = e := by
      by_contra ne
      have coeff := MvPolynomial.mem_support_iff.mp he
      exact coeff (by simp [sliceExteriorTerm, MvPolynomial.coeff_monomial, ne])
    rw [← eq, sliceExteriorExponent_apply]
    exact (Finset.mem_filter.mp u.property).2.2.2 i
      (fun hi => i.property (included hi))
  refine ⟨∑ u ∈ terms.attach, tprod F (fun i : SliceAngular tested => moment g a (u.val i)) ⊗ₜ
    (⟨sliceExteriorTerm selected q u.val, termBound u⟩ :
      MvPolynomial.restrictDegree (SliceExterior selected) F cutoff), ?_⟩
  simp only [exteriorInclusion, map_sum, TensorProduct.map_tmul, LinearMap.id_coe,
    id_eq, Submodule.subtype_apply, input]
  exact Finset.sum_attach terms (fun u : σ →₀ ℕ =>
    tprod F (fun i : SliceAngular tested => moment g a (u i)) ⊗ₜ sliceExteriorTerm selected q u)

omit [DecidableEq F] in
/-- The positive-axis condition follows from injectivity of the exact tensor
product map on the bounded exterior input space. -/
theorem paperRectangularInjectivity_of_tensor (W : WeierstrassCurve.Affine F) (n : ℕ)
    (large : 4 ≤ n+1)
    (injective : ∀ (draw : OrderedSample F (paperGridSize (n+1)))
      (selected tested : Finset (Fin (n+1))), tested ⊆ selected →
      selected.card = paperMaskCount (n+1)+1 → tested.card ≤ paperMaskCount (n+1) → tested.Nonempty →
      let cutoff := paperMaskCutoff (n+1)
      let d := paperSourceDegree (n+1)
      let a := (sampleGrid draw).card-(cutoff+1+d)-1
      let p := recursiveSemaevAt n W draw.1
      ∀ (fits : ∀ v ∈ p.support, ∀ i : SliceAngular tested, v i ≤ d)
        (x : Coefficients F selected tested (a+d)),
        x ∈ LinearMap.range (exteriorInclusion selected tested (a+d) cutoff) →
        sourceMap p selected tested a d fits x = 0 → x = 0) :
    PaperRectangularInjectivity W n := by
  intro draw q normal selected tested included core testedBound positive vanished hnonempty
  let cutoff := paperMaskCutoff (n+1)
  let d := paperSourceDegree (n+1)
  let grid := sampleGrid draw
  let a := grid.card-(cutoff+1+d)-1
  let g : Polynomial F := ∏ x ∈ grid, (Polynomial.X - Polynomial.C x)
  let p := recursiveSemaevAt n W draw.1
  have room : cutoff+1+d < grid.card := by
    change cutoff+1+d < (sampleGrid draw).card
    rw [sampleGrid_card]
    exact paperRectangularSlice_room (n+1) large
  have fits (v : Fin (n+1) →₀ ℕ) (hv : v ∈ p.support) (i : SliceAngular tested) : v i ≤ d := by
    exact (MvPolynomial.le_degreeOf_of_mem_support (i : Fin (n+1)) hv).trans
      (by simpa [p,d,paperSourceDegree] using recursiveSemaevAt_degreeOf_le n W draw.1 i)
  let x := input g q selected tested cutoff (a+d)
  apply (input_ne_zero grid q selected tested cutoff (a+d) (by omega) (by dsimp [a]; omega)
    normal hnonempty)
  apply injective draw selected tested included core testedBound positive fits x
    (input_mem_exteriorRange g q selected tested included cutoff (a+d))
  apply eq_zero_of_read_eq_zero selected tested a
  intro j hj
  rw [show read selected tested a j hj (sourceMap p selected tested a d fits x) = _ from
    sourceMap_read grid q p selected tested cutoff a d fits j hj]
  apply vanished j
  intro i
  change j i < grid.card-(cutoff+1+d)
  have hi := hj i
  dsimp only [a] at hi
  omega

section Exterior

variable {I : Type*} [Fintype I]

/-- An exponent in a rectangular polynomial basis is a tuple of bounded exponents. -/
def exteriorBasisIndex (b : ℕ) : (I → Fin (b+1)) ≃ {u : I →₀ ℕ // ∀ i, u i ≤ b} where
  toFun j := ⟨Finsupp.equivFunOnFinite.symm (fun i => (j i).val),
    fun i => Nat.le_of_lt_succ (j i).isLt⟩
  invFun u i := ⟨u.val i, Nat.lt_succ_of_le (u.property i)⟩
  left_inv j := by ext i; rfl
  right_inv u := by ext i; rfl

/-- Identify bounded exterior polynomials with the tensor product of their univariate factors. -/
def exteriorTensor (b : ℕ) :
    (⨂[F] _ : I, Bounded F b) ≃ₗ[F] MvPolynomial.restrictDegree I F b :=
  (Basis.piTensorProduct (fun _ : I => Polynomial.degreeLT.basis F (b+1))).equiv
    (MvPolynomial.basisRestrictSupport F {u : I →₀ ℕ | ∀ i, u i ≤ b}) (exteriorBasisIndex b)

omit [DecidableEq F] in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior tensor equivalence sends products of basis monomials to the matching monomial. -/
theorem exteriorTensor_tprod_basis (b : ℕ) (j : I → Fin (b+1)) :
    (exteriorTensor (F := F) b
      (tprod F (fun i => (Polynomial.degreeLT.basis F (b+1)) (j i)))).val =
      MvPolynomial.monomial (exteriorBasisIndex b j).val 1 := by
  classical
  rw [← Basis.piTensorProduct_apply (fun _ : I => Polynomial.degreeLT.basis F (b+1)),
    exteriorTensor, Basis.equiv_apply]
  change ((AddMonoidAlgebra.supportedEquivFinsupp
    {u : I →₀ ℕ | ∀ i, u i ≤ b}).symm (Finsupp.single (exteriorBasisIndex b j) (1 : F))).val = _
  simp [AddMonoidAlgebra.supportedEquivFinsupp, MvPolynomial.monomial]

open scoped Pointwise in
/-- Ordinary multiplication on the exterior box has the expected individual degree bounds. -/
def exteriorMultiply (b d : ℕ) (e : I →₀ ℕ) (degrees : ∀ i, e i ≤ d) :
    MvPolynomial.restrictDegree I F b →ₗ[F] MvPolynomial.restrictDegree I F (b+d) :=
  ((LinearMap.mulLeft F (MvPolynomial.monomial e (1 : F))).comp
    (MvPolynomial.restrictDegree I F b).subtype).codRestrict _ (by
      intro p
      let S := {u : I →₀ ℕ | ∀ i, u i ≤ b}
      let T := {u : I →₀ ℕ | ∀ i, u i ≤ d}
      let U := {u : I →₀ ℕ | ∀ i, u i ≤ b+d}
      have ht : MvPolynomial.monomial e (1 : F) ∈ MvPolynomial.restrictSupport F T := by
        rw [MvPolynomial.monomial_mem_restrictSupport]
        exact Or.inl degrees
      have prod := Submodule.mul_mem_mul ht (show p.val ∈ MvPolynomial.restrictSupport F S from p.property)
      rw [← MvPolynomial.restrictSupport_add] at prod
      have fits : T+S ⊆ U := by
        rintro _ ⟨t, ht, s, hs, rfl⟩ i
        change t i+s i ≤ b+d
        exact (Nat.add_le_add (ht i) (hs i)).trans_eq (Nat.add_comm _ _)
      exact MvPolynomial.restrictSupport_mono F fits prod)

omit [DecidableEq F] in
/-- Exterior multiplication by a multivariate monomial is the tensor of the factor multiplications. -/
theorem exteriorTensor_multiply (b d : ℕ) (e : I →₀ ℕ) (degrees : ∀ i, e i ≤ d) :
    (exteriorTensor (F := F) (b+d)).toLinearMap.comp
      (PiTensorProduct.map fun i : I => multiply (F := F) b d (e i) (degrees i)) =
    (exteriorMultiply (F := F) b d e degrees).comp (exteriorTensor (F := F) b).toLinearMap := by
  classical
  apply (Basis.piTensorProduct (fun _ : I => Polynomial.degreeLT.basis F (b+1))).ext
  intro j
  let j' : I → Fin (b+d+1) := fun i => ⟨e i+(j i).val,
    Nat.lt_succ_of_le ((Nat.add_le_add (degrees i) (Nat.le_of_lt_succ (j i).isLt)).trans_eq (Nat.add_comm _ _))⟩
  have factor (i : I) : multiply (F := F) b d (e i) (degrees i)
      (Polynomial.degreeLT.basis F (b+1) (j i)) = Polynomial.degreeLT.basis F (b+d+1) (j' i) := by
    apply Subtype.ext
    simp [multiply, j', pow_add]
  apply Subtype.ext
  simp only [Basis.piTensorProduct_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, factor, exteriorTensor_tprod_basis]
  change MvPolynomial.monomial (exteriorBasisIndex (b+d) j').val (1 : F) =
    MvPolynomial.monomial e 1 *
      (exteriorTensor (F := F) b (tprod F (fun i => (Polynomial.degreeLT.basis F (b+1)) (j i)))).val
  rw [exteriorTensor_tprod_basis, MvPolynomial.monomial_mul_monomial, one_mul]
  apply congrArg (fun u : I →₀ ℕ => MvPolynomial.monomial u (1 : F))
  ext i
  rfl

end Exterior

/-- The fully separated domain uses bounded univariate factors on both sets of axes. -/
abbrev SeparatedCoefficients (F : Type*) [Field F] (selected tested : Finset σ) (a b : ℕ) :=
  (⨂[F] _ : SliceAngular tested, Dual F (Bounded F a)) ⊗[F]
    (⨂[F] _ : SliceExterior selected, Bounded F b)

/-- Recombine the bounded exterior factors into the polynomial coefficient ring. -/
def includeSeparated (selected tested : Finset σ) (a b : ℕ) :
    SeparatedCoefficients F selected tested a b →ₗ[F] Coefficients F selected tested a :=
  (exteriorInclusion selected tested a b).comp
    (TensorProduct.map LinearMap.id (exteriorTensor (F := F) b).toLinearMap)

/-- With all axes separated, source multiplication is a sum of tensors of individual
univariate multiplication maps, dualized on the tested axes. -/
def separatedSourceMap (p : MvPolynomial σ F) (selected tested : Finset σ) (a b d : ℕ)
    (fits : ∀ v ∈ p.support, ∀ i, v i ≤ d) :
    SeparatedCoefficients F selected tested (a+d) b →ₗ[F]
      SeparatedCoefficients F selected tested a (b+d) :=
  ∑ v ∈ (p.support.filter (onFrozenSourceFace selected tested d)).attach,
    p.coeff v.val • TensorProduct.map
      (PiTensorProduct.map (fun i : SliceAngular tested =>
        (multiply (F := F) a d (v.val i) (fits v.val (Finset.mem_filter.mp v.property).1 i)).dualMap))
      (PiTensorProduct.map (fun i : SliceExterior selected =>
        multiply (F := F) b d (v.val i) (fits v.val (Finset.mem_filter.mp v.property).1 i)))

omit [DecidableEq F] in
/-- Recombining the exterior factors intertwines the fully separated map and the original one. -/
theorem sourceMap_includeSeparated (p : MvPolynomial σ F) (selected tested : Finset σ) (a b d : ℕ)
    (fits : ∀ v ∈ p.support, ∀ i, v i ≤ d) :
    (sourceMap p selected tested a d (fun v hv i => fits v hv i)).comp
      (includeSeparated selected tested (a+d) b) =
    (includeSeparated selected tested a (b+d)).comp (separatedSourceMap p selected tested a b d fits) := by
  classical
  unfold sourceMap separatedSourceMap
  apply TensorProduct.ext'
  intro l r
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hm (i : σ) : v.val i ≤ d := fits v.val (Finset.mem_filter.mp v.property).1 i
  have ext_mul := LinearMap.congr_fun
    (exteriorTensor_multiply (F := F) b d (sliceExteriorExponent selected v.val)
      (fun i : SliceExterior selected => hm i)) r
  have coe_ext_mul :
      (exteriorTensor (F := F) (b+d)
        (PiTensorProduct.map (fun i : SliceExterior selected => multiply (F := F) b d (v.val i) (hm i)) r)).val =
      MvPolynomial.monomial (sliceExteriorExponent selected v.val) (1 : F) *
        (exteriorTensor (F := F) b r).val :=
    congrArg Subtype.val ext_mul
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    includeSeparated, exteriorInclusion, TensorProduct.map_tmul, LinearMap.id_coe,
    id_eq, Submodule.subtype_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply, coe_ext_mul]
  rw [← TensorProduct.tmul_smul, ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rfl

omit [DecidableEq F] in
private theorem includeSeparated_injective (selected tested : Finset σ) (a b : ℕ) :
    Function.Injective (includeSeparated (F := F) selected tested a b) := by
  let A := ⨂[F] _ : SliceAngular tested, Dual F (Bounded F a)
  let B := MvPolynomial.restrictDegree (SliceExterior selected) F b
  obtain ⟨r, retract⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  have leftInv : Function.LeftInverse (TensorProduct.map (LinearMap.id : A →ₗ[F] A) r)
      (TensorProduct.map (LinearMap.id : A →ₗ[F] A) B.subtype) := by
    intro x
    rw [TensorProduct.map_map, LinearMap.id_comp, retract,
      TensorProduct.map_id, LinearMap.id_apply]
  have e_inj := (TensorProduct.congr (LinearEquiv.refl F A) (exteriorTensor (F := F) (I := SliceExterior selected) b)).injective
  exact leftInv.injective.comp e_inj

omit [DecidableEq F] in
/-- Injectivity of the fully separated source map rules out any kernel on
the original bounded exterior input. -/
theorem sourceMap_eq_zero_of_separated (p : MvPolynomial σ F) (selected tested : Finset σ)
    (a b d : ℕ) (fits : ∀ v ∈ p.support, ∀ i, v i ≤ d)
    (injective : Function.Injective (separatedSourceMap p selected tested a b d fits))
    (x : Coefficients F selected tested (a+d))
    (range : x ∈ LinearMap.range (exteriorInclusion selected tested (a+d) b))
    (zero : sourceMap p selected tested a d (fun v hv i => fits v hv i) x = 0) :
    x = 0 := by
  obtain ⟨u, ru⟩ := range
  let E : SeparatedCoefficients F selected tested (a+d) b ≃ₗ[F]
      (⨂[F] _ : SliceAngular tested, Dual F (Bounded F (a+d))) ⊗[F]
        (MvPolynomial.restrictDegree (SliceExterior selected) F b) :=
    TensorProduct.congr (LinearEquiv.refl F _) (exteriorTensor (F := F) b)
  obtain ⟨v, rv⟩ := E.surjective u
  have hv : includeSeparated selected tested (a+d) b v = x := by
    change exteriorInclusion selected tested (a+d) b (E v) = x
    rw [rv, ru]
  have h := LinearMap.congr_fun (sourceMap_includeSeparated p selected tested a b d fits) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, zero] at h
  have vz : v = 0 := injective (by
    rw [map_zero]
    exact includeSeparated_injective selected tested a (b+d) (by rw [← h, map_zero]))
  rw [← hv, vz, map_zero]

omit [DecidableEq F] in
/-- The arithmetic rectangular condition follows from injectivity of the
source map on fully separated projective-line factors. -/
theorem paperRectangularInjectivity_of_separated (W : WeierstrassCurve.Affine F) (n : ℕ)
    (large : 4 ≤ n+1)
    (injective : ∀ (draw : OrderedSample F (paperGridSize (n+1)))
      (selected tested : Finset (Fin (n+1))), tested ⊆ selected →
      selected.card = paperMaskCount (n+1)+1 → tested.card ≤ paperMaskCount (n+1) → tested.Nonempty →
      let b := paperMaskCutoff (n+1)
      let d := paperSourceDegree (n+1)
      let a := (sampleGrid draw).card-(b+1+d)-1
      let p := recursiveSemaevAt n W draw.1
      ∀ fits : ∀ v ∈ p.support, ∀ i, v i ≤ d,
        Function.Injective (separatedSourceMap p selected tested a b d fits)) :
    PaperRectangularInjectivity W n := by
  apply paperRectangularInjectivity_of_tensor W n large
  intro draw selected tested included core testedBound active b d a p _ x bounded zero
  have fit (v : Fin (n+1) →₀ ℕ) (hv : v ∈ p.support) (i : Fin (n+1)) : v i ≤ d :=
    (MvPolynomial.le_degreeOf_of_mem_support i hv).trans
      (by simpa [p,d,paperSourceDegree] using recursiveSemaevAt_degreeOf_le n W draw.1 i)
  exact sourceMap_eq_zero_of_separated p selected tested a b d fit
    (injective draw selected tested included core testedBound active fit) x bounded zero

end SemaevLastFall.RectangularTensor

#print axioms SemaevLastFall.RectangularTensor.sourceMap_read
#print axioms SemaevLastFall.RectangularTensor.input_ne_zero
#print axioms SemaevLastFall.RectangularTensor.eq_zero_of_read_eq_zero
#print axioms SemaevLastFall.RectangularTensor.paperRectangularInjectivity_of_tensor

#print axioms SemaevLastFall.RectangularTensor.exteriorTensor_multiply

#print axioms SemaevLastFall.RectangularTensor.sourceMap_includeSeparated

#print axioms SemaevLastFall.RectangularTensor.paperRectangularInjectivity_of_separated
