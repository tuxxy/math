import TernaryLWEDeterminant

/-! A determinant in the parameters of an actual filtered complex.
The polynomial-degree requirement is tested by fixed linear functionals.
No basis of the space of relations is required. -/
namespace TernaryLWE
open MvPolynomial SemaevLastFall
noncomputable section

variable {F X V U W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

def scalarFamily (F X : Type) [Field F] (d : ℕ) : Submodule F ((X → F) → F) where
  carrier := {u | ∃ P : MvPolynomial X F, P.totalDegree ≤ d ∧ ∀ x, eval x P = u x}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro u v ⟨P,hP,eP⟩ ⟨Q,hQ,eQ⟩
    exact ⟨P+Q,(totalDegree_add _ _).trans (max_le hP hQ),by simp [eP,eQ]⟩
  smul_mem' := by
    rintro c u ⟨P,hP,eP⟩
    exact ⟨C c * P,(totalDegree_mul _ _).trans (by simpa using hP),by simp [eP]⟩

def families (F X V : Type) [Field F] [AddCommGroup V] [Module F V] (d : ℕ) :
    Submodule F ((X → F) → V) where
  carrier := {u | ∀ φ : V →ₗ[F] F, (fun x => φ (u x)) ∈ scalarFamily F X d}
  zero_mem' := by
    intro φ
    exact ⟨0,by simp,by simp⟩
  add_mem' := by
    intro u v hu hv φ
    simpa only [Pi.add_apply, map_add,Pi.add_def] using
      Submodule.add_mem _ (hu φ) (hv φ)
  smul_mem' := by
    intro c u hu φ
    simpa only [Pi.smul_apply,map_smul,Pi.smul_def] using
      Submodule.smul_mem _ c (hu φ)

variable {d : ℕ}

theorem family_map {u : (X → F) → V} (hu : u ∈ families F X V d) (L : V →ₗ[F] W) :
    (fun x => L (u x)) ∈ families F X W d :=
  fun φ => hu (φ.comp L)

theorem family_const (v : V) : (fun _ => v) ∈ families F X V d :=
  fun φ => ⟨C (φ v),by simp,by simp⟩

theorem family_subtype (S : Submodule F V) {u : (X → F) → S}
    (hu : (fun x => (u x).val) ∈ families F X V d) : u ∈ families F X S d := by
  intro φ
  obtain ⟨ψ,hψ⟩ := φ.exists_extend
  rw [← hψ]
  exact hu ψ

theorem family_pi {J : Type} [Fintype J] {u : (X → F) → (J → V)}
    (hu : ∀ j, (fun x => u x j) ∈ families F X V d) :
    u ∈ families F X (J → V) d := by
  classical
  let L (j : J) : V →ₗ[F] (J → V) := LinearMap.single F (fun _ => V) j
  have he : u = ∑ j : J, (fun x => L j (u x j)) := by
    funext x j
    simp [Finset.sum_apply,L,Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun j _ => family_map (hu j) (L j))

theorem scalar_as_family {u : (X → F) → F} (hu : u ∈ scalarFamily F X d) :
    u ∈ families F X F d := by
  intro φ
  have he : (fun x => φ (u x)) = φ 1 • u := by
    funext x
    have := φ.map_smul (u x) (1 : F)
    simpa [mul_comm] using this
  rw [he]
  exact Submodule.smul_mem _ _ hu

theorem family_det [Finite V] [Module.Finite F V] (d : ℕ)
    (f : (X → F) → V →ₗ[F] W) (g : (X → F) → U →ₗ[F] V)
    (df : ∀ v, (fun x => f x v) ∈ families F X W d)
    (dg : ∀ u, (fun x => g x u) ∈ families F X V d)
    (zero : ∀ x u, f x (g x u) = 0)
    (x₀ : X → F) (hex : ∀ v, f x₀ v = 0 → ∃ u, g x₀ u = v) :
    ∃ P : MvPolynomial X F, eval x₀ P = 1 ∧ P.totalDegree ≤ Module.finrank F V * d ∧
      ∀ x, eval x P ≠ 0 → ∀ v, f x v = 0 → ∃ u, g x u = v := by
  classical
  obtain ⟨s,t,split⟩ := contract_at (f x₀) (g x₀) hex
  let M := fun x => s.comp (f x) + (g x).comp t
  let B := Module.finBasis F V
  have entry (i j : Fin (Module.finrank F V)) :
      ∃ P : MvPolynomial X F, P.totalDegree ≤ d ∧
        ∀ x, eval x P = LinearMap.toMatrix B B (M x) i j := by
    have e : (fun x => M x (B j)) ∈ families F X V d :=
      Submodule.add_mem _ (family_map (df _) s) (dg (t _))
    simp only [LinearMap.toMatrix_apply]
    exact e (B.coord i)
  choose P hP evalP using entry
  let mat := Matrix.of P
  have atX (x) : (eval x).mapMatrix mat = LinearMap.toMatrix B B (M x) := by
    ext i j
    exact evalP i j x
  refine ⟨mat.det,?_,?_,?_⟩
  · rw [RingHom.map_det,atX,show M x₀ = LinearMap.id from split,
      LinearMap.toMatrix_id, Matrix.det_one]
  · simpa only [Fintype.card_fin] using detDegreeBound mat d hP
  · intro x hx v hv
    rw [RingHom.map_det,atX] at hx
    have inj : Function.Injective (M x) := by
      intro a b h
      have hh := Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
      apply B.equivFun.injective
      apply hh
      simp only [Module.Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr,h]
    let step : LinearMap.ker (f x) → LinearMap.ker (f x) := fun y => ⟨g x (t y),zero _ _⟩
    have eq (y : LinearMap.ker (f x)) : M x y = (step y).val := by
      change s (f x y) + g x (t y) = g x (t y)
      rw [show f x y = 0 from y.property, map_zero,zero_add]
    have hi : Function.Injective step := by
      intro y z h
      exact Subtype.ext (inj (by rw [eq,eq,h]))
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi (⟨v,hv⟩ : LinearMap.ker (f x))
    exact ⟨t y,congrArg Subtype.val hy⟩

end
end TernaryLWE
