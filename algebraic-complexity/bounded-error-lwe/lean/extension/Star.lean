import OrderTwo

/-! A family of shifts with a common core yields the four-coordinate
test on its leaves if no competing shift interferes there. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable [Fintype σ] [DecidableEq σ] {L : Finset σ → Prop}
    {A : ι → σ → F} {b : ι → F} {x : σ → F} {c : Table σ ι F}
    {R S : Finset σ} {j : ℕ}

structure Star (c : Table σ ι F) (R S : Finset σ) : Prop where
  disjoint : Disjoint R S
  active : ∀ i ∈ S, c (insert i R) ≠ 0
  isolated : ∀ V ⊆ R ∪ S, c V ≠ 0 → R ⊆ V

theorem star_active (h : Fall L A b x j c) (six : (6:F) ≠ 0)
    (nz : ∀ i, x i ≠ 0) (order : R.card+1 = j) (star : Star c R S)
    (live : ∀ I ⊆ S, I.card = 4 → L (R ∪ I)) : ActiveOn A S := by
  let C := fun i => (x i)⁻¹ • c (insert i R)
  refine ⟨C,fun i hi => smul_ne_zero (inv_ne_zero (nz i)) (star.active i hi),?_⟩
  intro i hi u hu v hv w hw apart
  obtain ⟨iu,iv,iw,uv,uw,vw⟩ := apart
  let I : Finset σ := {i,u,v,w}
  let U := R ∪ I
  have sub : I ⊆ S := by simp [I,Finset.insert_subset_iff,hi,hu,hv,hw]
  have len : I.card = 4 := by simp [I,iu,iv,iw,uv,uw,vw]
  have dis := Disjoint.mono_right sub star.disjoint
  have z := h.cancel U (live I sub len)
    (by unfold U; rw [Finset.card_union_of_disjoint dis,len]; omega)
  let g (T : Finset σ) := alt U (col A b x T (c T))
  have miss (r) (hr : r ∈ S) : r ∉ R := fun a => Finset.disjoint_left.mp star.disjoint a hr
  have inc : U ⊆ R ∪ S := Finset.union_subset_union_right sub
  have reduce : ∑ T, g T = ∑ r ∈ I, g (insert r R) := by
    let shift : σ → Finset σ := fun r => insert r R
    have inj : Set.InjOn shift ↑I := by
      intro a ha b hb eq
      have ha' : a ∈ insert b R := (show a ∈ shift b from eq ▸ Finset.mem_insert_self _ _)
      exact (Finset.mem_insert.mp ha').resolve_right (miss _ (sub ha))
    rw [← Finset.sum_image (f:=g) inj]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro T _ out
    by_cases zero : c T = 0
    · simp [g,zero]
    apply alt_col_miss
    intro ht
    have core := star.isolated T (ht.trans inc) zero
    have one : (T \ R).card = 1 := by
      rw [Finset.card_sdiff_of_subset core,(h.layer T zero).2]; omega
    obtain ⟨r,er⟩ := Finset.card_eq_one.mp one
    have hr := Finset.mem_sdiff.mp (show r ∈ T \ R by rw [er]; simp)
    have ri : r ∈ I := (Finset.mem_union.mp (ht hr.1)).resolve_left hr.2
    apply out
    refine Finset.mem_image.mpr ⟨r,ri,?_⟩
    have eq := Finset.sdiff_union_of_subset core
    rw [er,Finset.singleton_union] at eq
    exact eq
  change alt U (∑ T, col A b x T (c T)) = 0 at z
  rw [map_sum,reduce] at z
  unfold I at z
  rw [Finset.sum_insert (by simp [iu,iv,iw]),Finset.sum_insert (by simp [uv,uw]),
    Finset.sum_insert (by simp [vw]),Finset.sum_singleton] at z
  let factor := -((-1:F)^j)*6
  have step (r a b' d : σ) (hr : r ∈ S) (ha : a ∈ S) (hb : b' ∈ S) (hd : d ∈ S)
      (e : U = insert a (insert b' (insert d (insert r R)))) (di : Apart r a b' d) :
      g (insert r R) = factor*(x a*x b'*x d)*entry A (c (insert r R)) a b' d := by
    obtain ⟨ra,rb,rd,ab,ad,bd⟩ := di
    unfold g
    rw [e,alt_col _ (by simp [ra.symm,miss _ ha]) (by simp [rb.symm,miss _ hb])
      (by simp [rd.symm,miss _ hd]) ab ad bd,Finset.card_insert_of_notMem (miss _ hr),order]
  rw [step i u v w hi hu hv hw (by ext; simp [U,I]; tauto) ⟨iu,iv,iw,uv,uw,vw⟩,
      step u i v w hu hi hv hw (by ext; simp [U,I]; tauto) ⟨iu.symm,uv,uw,iv,iw,vw⟩,
      step v i u w hv hi hu hw (by ext; simp [U,I]; tauto) ⟨iv.symm,uv.symm,vw,iu,iw,uw⟩,
      step w i u v hw hi hu hv (by ext; simp [U,I]) ⟨iw.symm,uw.symm,vw.symm,iu,iv,uv⟩] at z
  have nf : factor ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by simp))) six
  have nzp : factor*x i*x u*x v*x w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero nf (nz _)) (nz _)) (nz _)) (nz _)
  apply mul_left_cancel₀ nzp
  rw [mul_zero,← z]
  simp only [quad,together,C,Pi.smul_apply,smul_eq_mul,entry,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have zi := nz i
  have zu := nz u
  have zv := nz v
  have zw := nz w
  field_simp
  ring

end
end TernaryLWE.Extension.First
