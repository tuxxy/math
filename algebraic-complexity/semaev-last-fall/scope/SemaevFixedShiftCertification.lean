import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Span.Basic

namespace SemaevFixedShiftCertification

variable {m : ℕ} [NeZero m]

/-- If the tuples cover the cyclic group, their fixed-shift rows and one
normalization force every assigned tuple value to be its actual logarithm.
The actual group values are expressed in the generator coordinate. -/
theorem tuple_log_of_fixed_shifts {Tuple : Type*}
    (value assigned : Tuple → ZMod m) (covers : Function.Surjective value)
    (generatorTuple : Tuple) (hgen : value generatorTuple = 1)
    (hnorm : assigned generatorTuple = 1)
    (hshift : ∀ a b, value b = value a + 1 → assigned b = assigned a + 1) :
    assigned = value := by
  classical
  let repr (a : ZMod m) := Classical.choose (covers a)
  have hrepr (a : ZMod m) : value (repr a) = a := Classical.choose_spec (covers a)
  have sameValue (a b : Tuple) (h : value a = value b) : assigned a = assigned b := by
    let c := repr (value a + 1)
    have ha := hshift a c (hrepr _)
    have hb := hshift b c (by simpa only [← h] using hrepr (value a + 1))
    exact add_right_cancel (ha.symm.trans hb)
  let f (a : ZMod m) := assigned (repr a)
  have step (a : ZMod m) : f (a + 1) = f a + 1 :=
    hshift (repr a) (repr (a + 1)) (by simp only [hrepr])
  have atOne : f 1 = 1 := (sameValue _ _ ((hrepr 1).trans hgen.symm)).trans hnorm
  have atZero : f 0 = 0 := by
    have h : f 0 + 1 = 0 + 1 := (step 0).symm.trans (by simpa using atOne)
    exact add_right_cancel h
  have onNat (n : ℕ) : f (n : ZMod m) = (n : ZMod m) := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using atZero
    | succ n ih => rw [Nat.cast_succ, step, ih]
  funext a
  have h := onNat (value a).val
  rw [ZMod.natCast_zmod_val] at h
  exact (sameValue a (repr (value a)) (hrepr _).symm).trans h

/-- A verified row disagreeing with a feasible alternative is independent of
the previously imposed rows. The difference of the two assignments is `v`. -/
theorem row_outside_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (rows : Set (Module.Dual K V)) (v : V) (new : Module.Dual K V)
    (hold : ∀ row ∈ rows, row v = 0) (hnew : new v ≠ 0) :
    new ∉ Submodule.span K rows := by
  intro hmem
  have hsubset : rows ⊆ LinearMap.ker (Module.Dual.eval K V v) := hold
  exact hnew ((Submodule.span_le.mpr hsubset) hmem)

end SemaevFixedShiftCertification
