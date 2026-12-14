module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Span

/-!
# The affine algebra of adding an effective Cartier component

In an affine chart, the short exact sequence comparing the divisor with
equation `f*g` to the divisor with equation `f` uses multiplication by `f`.
The calculation allows `f` and `g` to share factors, as required by the
component filtration of the pulled-back summation divisor.
-/

@[expose] public section

namespace SemaevGeometry.DivisorFiltration

variable {R : Type*} [CommRing R]

/-- A principal ideal viewed as a submodule of the coordinate ring. -/
abbrev principal (f : R) : Submodule R R := Ideal.span ({f} : Set R)

private theorem mem_principal {f r : R} : r ∈ principal f ↔ f ∣ r :=
  Ideal.mem_span_singleton

/-- The inclusion on the affine chart is multiplication by the equation of
the divisor already added. -/
def multiply (f g : R) : (R ⧸ principal g) →ₗ[R] (R ⧸ principal (f * g)) :=
  (principal g).mapQ (principal (f * g)) (LinearMap.mulLeft R f) (by
    intro r hr
    rcases mem_principal.mp hr with ⟨a, rfl⟩
    exact mem_principal.mpr ⟨a, by simp [mul_assoc]⟩)

/-- The restriction map from the sum divisor to the previously added one. -/
def restrict (f g : R) : (R ⧸ principal (f * g)) →ₗ[R] (R ⧸ principal f) :=
  (principal (f * g)).mapQ (principal f) LinearMap.id (by
    intro r hr
    rcases mem_principal.mp hr with ⟨a, rfl⟩
    exact mem_principal.mpr ⟨g * a, by simp [mul_assoc]⟩)

/-- The affine inclusion is injective whenever `f` is a nonzerodivisor. -/
theorem multiply_injective (f g : R) (regular : Function.Injective (fun r : R => f * r)) :
    Function.Injective (multiply f g) := by
  rw [← LinearMap.ker_eq_bot]
  ext z
  obtain ⟨r, rfl⟩ := (principal g).mkQ_surjective z
  rw [LinearMap.mem_ker, Submodule.mem_bot]
  change (principal (f * g)).mkQ (f * r) = 0 ↔ (principal g).mkQ r = 0
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_principal]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, regular (ha.trans (mul_assoc f g a))⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (mul_assoc f g a).symm⟩

/-- The image of multiplication is exactly the kernel of restriction. -/
theorem exact_multiply_restrict (f g : R) : Function.Exact (multiply f g) (restrict f g) := by
  intro z
  obtain ⟨r, rfl⟩ := (principal (f * g)).mkQ_surjective z
  constructor
  · intro hz
    change (principal f).mkQ r = 0 at hz
    simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_principal] at hz
    obtain ⟨a, rfl⟩ := hz
    exact ⟨(principal g).mkQ a, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := (principal g).mkQ_surjective z
    rw [← hz]
    change (principal f).mkQ (f * a) = 0
    simp [mem_principal]

/-- Restriction is surjective, by choosing a lift in the affine ring. -/
theorem restrict_surjective (f g : R) : Function.Surjective (restrict f g) := by
  intro z
  obtain ⟨r, rfl⟩ := (principal f).mkQ_surjective z
  exact ⟨(principal (f * g)).mkQ r, rfl⟩

end SemaevGeometry.DivisorFiltration
