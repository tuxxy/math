import SplitPair

/-! The symmetric pair test. A first-order rigid submatrix can recover
the coefficients on two additional positions once all its internal
pair coefficients vanish. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

abbrev Coeff (σ ι F : Type) := σ → σ → ι → F

def quint (A : ι → σ → F) (c : Coeff σ ι F) (a i j k l : σ) : F :=
  entry A (c a i) j k l + entry A (c a j) i k l +
  entry A (c a k) i j l + entry A (c a l) i j k +
  entry A (c i j) a k l + entry A (c i k) a j l +
  entry A (c i l) a j k + entry A (c j k) a i l +
  entry A (c j l) a i k + entry A (c k l) a i j

def distinct5 (a i j k l : σ) :=
  a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l ∧ Apart i j k l

def vanish5 (A : ι → σ → F) (c : Coeff σ ι F) :=
  ∀ a i j k l, distinct5 a i j k l → quint A c a i j k l = 0

def Rigid2 (A : ι → σ → F) :=
  ∀ c : Coeff σ ι F, (∀ a b, c a b = c b a) → vanish5 A c → ∀ i j, i ≠ j → c i j = 0

variable {A : ι → σ → F} {B : ι → τ → F} {c : Coeff σ ι F}
    {a b : σ} {e : τ ↪ σ}

lemma quad_entries (A : ι → σ → F) (u : σ → ι → F) (i j k l : σ) :
    quad (together A u i) (together A u j) (together A u k) (together A u l) =
    entry A (u i) j k l + entry A (u j) i k l + entry A (u k) i j l + entry A (u l) i j k := by
  simp only [quad,entry,together,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  ring

lemma rigid_three [Nonempty σ] (rig : Rigid A) (v : ι → F)
    (z : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → entry A v i j k = 0) : v = 0 := by
  have zero := rig (fun _ => v) (by
    intro i j k l d
    obtain ⟨ij,ik,il,jk,jl,kl⟩ := d
    rw [quad_entries,z _ _ _ jk jl kl,z _ _ _ ik il kl,z _ _ _ ij il jl,z _ _ _ ij ik jk]
    simp)
  exact congrFun zero (Classical.arbitrary σ)

lemma apart_map (e : τ ↪ σ) {i j k l : τ} (h : Apart i j k l) :
    Apart (e i) (e j) (e k) (e l) := by simpa [Apart] using h

lemma map5 (e : τ ↪ σ) {a i j k l : τ} (h : distinct5 a i j k l) :
    distinct5 (e a) (e i) (e j) (e k) (e l) := by simpa [distinct5,Apart] using h

lemma restrict5 (v : vanish5 A c) (map : ∀ h i, A h (e i) = B h i) :
    vanish5 B (fun i j => c (e i) (e j)) := by
  intro a i j k l d
  simpa only [quint,entry,map] using v _ _ _ _ _ (map5 e d)

/-- Two identical columns give identical pair coefficients against a
rigid set of other columns. -/
theorem twin (v : vanish5 A c) (map : ∀ h i, A h (e i) = B h i) (rig : Rigid B)
    (da : ∀ i, a ≠ e i) (db : ∀ i, b ≠ e i) (eq : ∀ h, A h a = A h b) :
    ∀ i, c a (e i) = c b (e i) := by
  have zero := rig (fun i => c a (e i) - c b (e i)) (by
    intro i j k l d
    have d' := apart_map e d
    have u := v a (e i) (e j) (e k) (e l) ⟨da _,da _,da _,da _,d'⟩
    have w := v b (e i) (e j) (e k) (e l) ⟨db _,db _,db _,db _,d'⟩
    rw [quad_entries]
    simp only [quint,entry,map,eq,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] at *
    linear_combination u - w)
  exact fun i => sub_eq_zero.mp (congrFun zero i)

lemma touch (v : vanish5 A c) (map : ∀ h i, A h (e i) = B h i) (rig : Rigid B)
    (inner : ∀ i j, i ≠ j → c (e i) (e j) = 0) (da : ∀ i, a ≠ e i) :
    ∀ i, c a (e i) = 0 := by
  have zero := rig (fun i => c a (e i)) (by
    intro i j k l d
    have u := v a (e i) (e j) (e k) (e l) ⟨da _,da _,da _,da _,apart_map e d⟩
    obtain ⟨ij,ik,il,jk,jl,kl⟩ := d
    rw [quad_entries]
    simpa [quint,entry,inner _ _ ij,inner _ _ ik,inner _ _ il,inner _ _ jk,inner _ _ jl,
      inner _ _ kl,map] using u)
  exact fun i => congrFun zero i

theorem endpoints [Nonempty τ] (v : vanish5 A c) (map : ∀ h i, A h (e i) = B h i)
    (rig : Rigid B) (inner : ∀ i j, i ≠ j → c (e i) (e j) = 0)
    (da : ∀ i, a ≠ e i) (db : ∀ i, b ≠ e i) (ab : a ≠ b) : c a b = 0 := by
  have za := touch v map rig inner da
  have zb := touch v map rig inner db
  apply rigid_three rig
  intro i j k ij ik jk
  have u := v a b (e i) (e j) (e k)
    ⟨ab,da _,da _,da _,db _,db _,db _,e.injective.ne ij,e.injective.ne ik,e.injective.ne jk⟩
  simpa [quint,entry,map,za,zb,inner _ _ ij,inner _ _ ik,inner _ _ jk] using u

end
end TernaryLWE.Extension.First
