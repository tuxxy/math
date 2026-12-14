module

public import SemaevTwoTorsionTranslation
public import SemaevAffineAddition
public import SemaevGlobalTranslation
public import SemaevRationalMorphisms
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Abel

/-!
# The shifted affine cover for global addition

The three simple roots of the short cubic give the nonzero two-torsion
points over an algebraically closed field. Translates of the secant open
cover the square and give the global addition map.
-/

public section

namespace SemaevGeometry.Abscissa

open Polynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {K : Type u} [Field K]

/-- The origin and the three points at the roots of the short cubic provide
four shifts of order dividing two. -/
theorem exists_four_twoTorsion_shifts [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) :
    ∃ T : Finset W.Point, T.card = 4 ∧
      (∀ t ∈ T, t+t = 0) ∧ (∀ t ∈ T, t = 0 ∨ ∃ (x : K) (h : W.Nonsingular x 0), t = .some x 0 h) := by
  let f : K[X] := X^3 + C W.a₄ * X + C W.a₆
  have hdegree : f.natDegree = 3 := by
    dsimp only [f]
    compute_degree!
  have hf : f ≠ 0 := by
    intro z
    simp [z] at hdegree
  have nonsing (x : K) (hx : f.IsRoot x) : W.Nonsingular x 0 := by
    apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    apply (W.equation_iff _ _).mpr
    simpa [f, Polynomial.IsRoot, short₁, short₂, short₃, eq_comm] using hx
  have nodup : f.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [Polynomial.count_roots]
    by_contra! h
    obtain ⟨hr, hd⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hf).mp h
    apply twoTorsion_beta_ne_zero W short₁ short₂ short₃ (nonsing x hr)
    change (derivative (X^3 + C W.a₄ * X + C W.a₆)).eval x = 0 at hd
    rw [derivative_add, derivative_add, derivative_pow, derivative_C_mul_X, derivative_C,
      add_zero, derivative_X, mul_one] at hd
    simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X, Nat.cast_ofNat, Nat.reduceSub] using hd
  let s := f.roots.toFinset
  have hcard : s.card = 3 := by
    rw [show s = f.roots.toFinset by rfl, Multiset.toFinset_card_of_nodup nodup,
      ← (IsAlgClosed.splits f).natDegree_eq_card_roots, hdegree]
  let mapRoot : (↥s) ↪ W.Point :=
    ⟨fun x => .some x.val 0 (nonsing x.val ((Polynomial.mem_roots hf).mp (Multiset.mem_toFinset.mp x.prop))),
      by
        intro x y e
        apply Subtype.ext
        exact (WeierstrassCurve.Affine.Point.some.inj e).1⟩
  let affinePts := s.attach.map mapRoot
  have hzero : (0 : W.Point) ∉ affinePts := by
    intro h
    obtain ⟨r, _, e⟩ := Finset.mem_map.mp h
    cases e
  let T := insert 0 affinePts
  have hsize : T.card = 4 := by
    simp only [T, Finset.card_insert_of_notMem hzero, affinePts, Finset.card_map, Finset.card_attach, hcard]
  have shape : ∀ t ∈ T, t = 0 ∨ ∃ (x : K) (h : W.Nonsingular x 0), t = .some x 0 h := by
    intro t ht
    rcases Finset.mem_insert.mp ht with eq | mem
    · exact Or.inl eq
    · obtain ⟨x, _, e⟩ := Finset.mem_map.mp mem
      exact Or.inr ⟨x.val, _, e.symm⟩
  refine ⟨T, hsize, ?_, shape⟩
  intro t ht
  rcases shape t ht with rfl | ⟨x, h, rfl⟩
  · exact zero_add 0
  · exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (h₁ := h)
      (by simp [WeierstrassCurve.Affine.negY, short₁, short₃])

section Addition

variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)

local notation "SpecK" => Spec (CommRingCat.of K)
local notation "E" => gluedCurve W.a₄ W.a₆
local notation "π" => gluedCurveStructure W.a₄ W.a₆
local notation "S" => CurveSquare W.a₄ W.a₆
local notation "l" => pullback.fst π π
local notation "r" => pullback.snd π π
local notation "A" => Spec (CommRingCat.of (AffineAdditionRing W.a₄ W.a₆))
local notation "j" => affineAdditionInclusion W.a₄ W.a₆
local notation "secant" => affineAddition W.a₄ W.a₆
local notation "φ" => weierstrassRationalPointEquiv W short₁ short₂ short₃

omit [W.IsElliptic] in
include short₁ short₂ short₃ in
private theorem affine_pair_of_nonzero_ne_and_ne_neg (P Q : W.Point)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (he : Q ≠ P) (hn : Q ≠ -P) :
    ∃ (x₁ y₁ x₂ y₂ : K) (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂),
      P = .some x₁ y₁ h₁ ∧ Q = .some x₂ y₂ h₂ ∧ x₁ ≠ x₂ := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some x₂ y₂ h₂ =>
      refine ⟨x₁, y₁, x₂, y₂, h₁, h₂, rfl, rfl, ?_⟩
      intro hx
      subst x₂
      have y₁sq := weierstrass_nonsingular_on_shortEquation W short₁ short₂ short₃ h₁
      have y₂sq := weierstrass_nonsingular_on_shortEquation W short₁ short₂ short₃ h₂
      rcases (Commute.all y₂ y₁).sq_eq_sq_iff_eq_or_eq_neg.mp (y₂sq.trans y₁sq.symm) with h | h
      · subst y₂
        exact he rfl
      · apply hn
        rw [WeierstrassCurve.Affine.Point.neg_some]
        exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
          ⟨rfl, by simpa [WeierstrassCurve.Affine.negY, short₁, short₃] using h⟩

/-- The point of the scheme square with the two specified Weierstrass coordinates. -/
noncomputable def pairPoint (P Q : W.Point) : SpecK ⟶ S :=
  pullback.lift (φ P).val (φ Q).val ((φ P).property.trans (φ Q).property.symm)

@[reassoc, simp] theorem pairPoint_fst (P Q : W.Point) :
    pairPoint W short₁ short₂ short₃ P Q ≫ l = (φ P).val := pullback.lift_fst _ _ _

@[reassoc, simp] theorem pairPoint_snd (P Q : W.Point) :
    pairPoint W short₁ short₂ short₃ P Q ≫ r = (φ Q).val := pullback.lift_snd _ _ _

private noncomputable def projectFirst (p : SpecK ⟶ S) (hp : p ≫ l ≫ π = 𝟙 _) : W.Point :=
  (φ).symm ⟨p ≫ l, by simpa only [Category.assoc] using hp⟩

private noncomputable def projectSecond (p : SpecK ⟶ S) (hp : p ≫ l ≫ π = 𝟙 _) : W.Point :=
  (φ).symm ⟨p ≫ r, by simpa only [Category.assoc, ← pullback.condition] using hp⟩

private theorem project_pairValue (p : SpecK ⟶ S) (hp : p ≫ l ≫ π = 𝟙 _) :
    pairPoint W short₁ short₂ short₃ (projectFirst W short₁ short₂ short₃ p hp)
      (projectSecond W short₁ short₂ short₃ p hp) = p := by
  apply pullback.hom_ext
  · simp only [pairPoint_fst, projectFirst, Equiv.apply_symm_apply]
  · simp only [pairPoint_snd, projectSecond, Equiv.apply_symm_apply]

private noncomputable def pairTranslate (f g : E ⟶ E) (hf : f ≫ π = π) (hg : g ≫ π = π) : S ⟶ S :=
  pullback.lift (l ≫ f) (r ≫ g) (by simp only [Category.assoc, hf, hg, pullback.condition])

omit [W.IsElliptic] in
@[reassoc, simp] private theorem pairTranslate_fst (f g : E ⟶ E) (hf : f ≫ π = π) (hg : g ≫ π = π) :
    pairTranslate W f g hf hg ≫ l = l ≫ f := pullback.lift_fst _ _ _

omit [W.IsElliptic] in
@[reassoc, simp] private theorem pairTranslate_snd (f g : E ⟶ E) (hf : f ≫ π = π) (hg : g ≫ π = π) :
    pairTranslate W f g hf hg ≫ r = r ≫ g := pullback.lift_snd _ _ _

variable [DecidableEq K]

private theorem affineAddition_law_at_pair (q : SpecK ⟶ A) (P Q : W.Point)
    (hpair : q ≫ j = pairPoint W short₁ short₂ short₃ P Q) :
    q ≫ secant = (φ (P+Q)).val := by
  have hq : q ≫ j ≫ l ≫ π = 𝟙 _ := by
    rw [← Category.assoc, ← Category.assoc, hpair, pairPoint_fst]
    exact (φ P).property
  obtain ⟨x₁,y₁,x₂,y₂,h₁,h₂,hx,rfl⟩ := affineAdditionPoint_exists _ _ q hq
  have h₁' : W.Nonsingular x₁ y₁ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp ((W.equation_iff _ _).mpr
      (by simpa [short₁, short₂, short₃] using h₁))
  have h₂' : W.Nonsingular x₂ y₂ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp ((W.equation_iff _ _).mpr
      (by simpa [short₁, short₂, short₃] using h₂))
  have first : .some x₁ y₁ h₁' = P := by
    apply (φ).injective
    apply Subtype.ext
    rw [weierstrassRationalPointEquiv_some, ← pairPoint_fst, ← hpair, Category.assoc]
    exact (affineAdditionPoint_fst ..).symm
  have second : .some x₂ y₂ h₂' = Q := by
    apply (φ).injective
    apply Subtype.ext
    rw [weierstrassRationalPointEquiv_some, ← pairPoint_snd, ← hpair, Category.assoc]
    exact (affineAdditionPoint_snd ..).symm
  subst P Q
  exact affineAdditionPoint_add_weierstrass W short₁ short₂ short₃ h₁' h₂' hx

private noncomputable def shiftMorphism (T : Finset W.Point)
    (shape : ∀ t ∈ T, t = 0 ∨ ∃ (x : K) (h : W.Nonsingular x 0), t = .some x 0 h)
    (t : T) : E ⟶ E :=
  if h : t.val = 0 then 𝟙 _ else
    let ex := (shape t.val t.property).resolve_left h
    twoTorsionTranslationOfPoint W short₁ short₂ short₃ ex.choose ex.choose_spec.choose

omit [W.IsElliptic] in
private theorem shiftMorphism_over (T : Finset W.Point)
    (shape : ∀ t ∈ T, t = 0 ∨ ∃ (x : K) (h : W.Nonsingular x 0), t = .some x 0 h) (t : T) :
    shiftMorphism W short₁ short₂ short₃ T shape t ≫ π = π := by
  unfold shiftMorphism
  split
  · exact Category.id_comp _
  · exact twoTorsionTranslationOfPoint_over ..

private theorem shiftMorphism_point (T : Finset W.Point)
    (shape : ∀ t ∈ T, t = 0 ∨ ∃ (x : K) (h : W.Nonsingular x 0), t = .some x 0 h)
    (t : T) (P : W.Point) :
    (φ P).val ≫ shiftMorphism W short₁ short₂ short₃ T shape t = (φ (P+t.val)).val := by
  unfold shiftMorphism
  split
  next h => simp [h]
  next h =>
    let ex := (shape t.val t.property).resolve_left h
    exact (twoTorsionTranslationOfPoint_apply W short₁ short₂ short₃ _ _ P).trans
      (congrArg (fun t' => (φ (P+t')).val) ex.choose_spec.choose_spec.symm)

/-- Translation of both inputs into the secant open and translation back on the output
give a global addition map. Its point law is the Weierstrass group operation. -/
theorem exists_weierstrassAddition [IsAlgClosed K] [IsSeparated π] [IsReduced S] :
    ∃ add : S ⟶ E, add ≫ π = l ≫ π ∧ ∀ P Q : W.Point,
      pairPoint W short₁ short₂ short₃ P Q ≫ add = (φ (P+Q)).val := by
  classical
  have : LocallyOfFiniteType π := gluedCurveStructure_locallyOfFiniteType W.a₄ W.a₆
  have : LocallyOfFiniteType (l ≫ π) := inferInstance
  obtain ⟨T, four, torsion, shape⟩ := exists_four_twoTorsion_shifts W short₁ short₂ short₃
  let shift := shiftMorphism W short₁ short₂ short₃ T shape
  have over (t : T) : shift t ≫ π = π := shiftMorphism_over W short₁ short₂ short₃ T shape t
  have shiftPoint (t : T) (P : W.Point) : (φ P).val ≫ shift t = (φ (P+t.val)).val :=
    shiftMorphism_point W short₁ short₂ short₃ T shape t P
  let τ (i : T × T) := pairTranslate W (shift i.1) (shift i.2) (over i.1) (over i.2)
  have τpoint (i : T × T) (P Q : W.Point) :
      pairPoint W short₁ short₂ short₃ P Q ≫ τ i =
        pairPoint W short₁ short₂ short₃ (P+i.1.val) (Q+i.2.val) := by
    apply pullback.hom_ext
    · simp only [τ, Category.assoc, pairTranslate_fst, pairPoint_fst_assoc, pairPoint_fst, shiftPoint]
    · simp only [τ, Category.assoc, pairTranslate_snd, pairPoint_snd_assoc, pairPoint_snd, shiftPoint]
  let U (i : T × T) := pullback j (τ i)
  let incl (i : T × T) : U i ⟶ S := pullback.snd j (τ i)
  let toAffine (i : T × T) : U i ⟶ A := pullback.fst j (τ i)
  have cond (i : T × T) : toAffine i ≫ j = incl i ≫ τ i := pullback.condition
  have iOpen (i : T × T) : IsOpenImmersion (incl i) :=
    inferInstanceAs (IsOpenImmersion (pullback.snd j (τ i)))
  have covers (p : SpecK ⟶ S) (hp : p ≫ l ≫ π = 𝟙 _) :
      ∃ i : T × T, ∃ q : SpecK ⟶ U i, p = q ≫ incl i := by
    let P := projectFirst W short₁ short₂ short₃ p hp
    let Q := projectSecond W short₁ short₂ short₃ p hp
    obtain ⟨t, ht, s, hs, hPt, hQs, he, hn⟩ := exists_affine_addition_shifts T (by omega) P Q
    let i : T × T := (⟨t,ht⟩,⟨s,hs⟩)
    obtain ⟨x₁,y₁,x₂,y₂,h₁,h₂,eP,eQ,hx⟩ :=
      affine_pair_of_nonzero_ne_and_ne_neg W short₁ short₂ short₃ (P+t) (Q+s) hPt hQs he hn
    let q := affineAdditionPoint W.a₄ W.a₆ x₁ y₁ x₂ y₂
      (weierstrass_nonsingular_on_shortEquation W short₁ short₂ short₃ h₁)
      (weierstrass_nonsingular_on_shortEquation W short₁ short₂ short₃ h₂) hx
    have hq : q ≫ j = p ≫ τ i := by
      rw [← project_pairValue W short₁ short₂ short₃ p hp, τpoint]
      change q ≫ j = pairPoint W short₁ short₂ short₃ (P+t) (Q+s)
      rw [eP, eQ]
      apply pullback.hom_ext
      · rw [pairPoint_fst, weierstrassRationalPointEquiv_some, Category.assoc]
        exact affineAdditionPoint_fst ..
      · rw [pairPoint_snd, weierstrassRationalPointEquiv_some, Category.assoc]
        exact affineAdditionPoint_snd ..
    exact ⟨i, pullback.lift q p hq, (pullback.lift_snd ..).symm⟩
  have unionOpen : IsOpen (⋃ i, Set.range (incl i)) :=
    isOpen_iUnion fun i => (incl i).isOpenEmbedding.isOpen_range
  have unionAll : (⋃ i, Set.range (incl i)) = Set.univ := by
    apply open_eq_univ_of_covers_rationalPoints (l ≫ π) _ unionOpen
    intro p hp
    obtain ⟨i, q, hq⟩ := covers p hp
    exact Set.mem_iUnion.mpr ⟨i, q (IsLocalRing.closedPoint K), by rw [hq]; rfl⟩
  let cover : (S).OpenCover := {
    I₀ := T × T
    X := U
    f := incl
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x => ?_, iOpen⟩
      exact Set.mem_iUnion.mp (unionAll.symm ▸ Set.mem_univ x) }
  let localAdd (i : cover.I₀) := toAffine i ≫ secant ≫ shift i.1 ≫ shift i.2
  have localOver (i : cover.I₀) : localAdd i ≫ π = cover.f i ≫ l ≫ π := by
    simp only [localAdd, cover, Category.assoc, over, affineAddition_over]
    rw [← Category.assoc, cond, Category.assoc, pairTranslate_fst_assoc, over]
  let value (p : SpecK ⟶ S) (hp : p ≫ l ≫ π = 𝟙 _) :=
    (φ ((projectFirst W short₁ short₂ short₃ p hp) + (projectSecond W short₁ short₂ short₃ p hp))).val
  have localValue (i : cover.I₀) (q : SpecK ⟶ cover.X i) (hq : (q ≫ cover.f i) ≫ l ≫ π = 𝟙 _) :
      q ≫ localAdd i = value (q ≫ cover.f i) hq := by
    let p := q ≫ incl i
    let P := projectFirst W short₁ short₂ short₃ p hq
    let Q := projectSecond W short₁ short₂ short₃ p hq
    have hpair : (q ≫ toAffine i) ≫ j =
        pairPoint W short₁ short₂ short₃ (P+i.1.val) (Q+i.2.val) := by
      rw [Category.assoc, cond, ← Category.assoc]
      exact (congrArg (fun h => h ≫ τ i) (project_pairValue W short₁ short₂ short₃ p hq).symm).trans
        (τpoint i P Q)
    have hsec := affineAddition_law_at_pair W short₁ short₂ short₃ _ _ _ hpair
    have cancel : (P+i.1.val)+(Q+i.2.val)+i.1.val+i.2.val = P+Q := calc
      _ = P+Q+(i.1.val+i.1.val)+(i.2.val+i.2.val) := by abel
      _ = _ := by rw [torsion _ i.1.property, torsion _ i.2.property, add_zero, add_zero]
    dsimp only [localAdd, value]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hsec, shiftPoint, shiftPoint, cancel]
  obtain ⟨add, addOver, pointLaw⟩ :=
    exists_hom_glued_on_rationalPoints (l ≫ π) π cover localAdd localOver value localValue
  refine ⟨add, addOver, fun P Q => ?_⟩
  have hp : pairPoint W short₁ short₂ short₃ P Q ≫ l ≫ π = 𝟙 _ := by
    rw [pairPoint_fst_assoc]
    exact (φ P).property
  have hP : projectFirst W short₁ short₂ short₃ (pairPoint W short₁ short₂ short₃ P Q) hp = P := by
    apply (φ).injective
    apply Subtype.ext
    simp only [projectFirst, Equiv.apply_symm_apply, pairPoint_fst]
  have hQ : projectSecond W short₁ short₂ short₃ (pairPoint W short₁ short₂ short₃ P Q) hp = Q := by
    apply (φ).injective
    apply Subtype.ext
    simp only [projectSecond, Equiv.apply_symm_apply, pairPoint_snd]
  simpa only [value, hP, hQ] using pointLaw _ hp

/-- The global addition morphism on the square over the coefficient field. -/
noncomputable def weierstrassAddition [IsAlgClosed K] [IsSeparated π] [IsReduced S] : S ⟶ E :=
  (exists_weierstrassAddition W short₁ short₂ short₃).choose

@[reassoc, simp]
theorem weierstrassAddition_over [IsAlgClosed K] [IsSeparated π] [IsReduced S] :
    weierstrassAddition W short₁ short₂ short₃ ≫ π = l ≫ π :=
  (exists_weierstrassAddition W short₁ short₂ short₃).choose_spec.1

@[reassoc, simp]
theorem weierstrassAddition_apply [IsAlgClosed K] [IsSeparated π] [IsReduced S] (P Q : W.Point) :
    pairPoint W short₁ short₂ short₃ P Q ≫ weierstrassAddition W short₁ short₂ short₃ =
      (φ (P+Q)).val :=
  (exists_weierstrassAddition W short₁ short₂ short₃).choose_spec.2 P Q

end Addition

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.exists_weierstrassAddition
#print axioms SemaevGeometry.Abscissa.weierstrassAddition_apply
