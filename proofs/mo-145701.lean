import OMAStatements.S_mo_145701
import Mathlib
open Matrix OMA.S_mo_145701
namespace OMA.Proof145701
variable {R : Type*} [CommRing R] {n : ℕ}
private def elem {i j : Fin n} (h : i ≠ j) (a : R) : GroupN n R where
  val := transvection i j a
  inv := transvection i j (-a)
  val_inv := by rw [transvection_mul_transvection_same _ _ h]; simp [transvection]
  inv_val := by rw [transvection_mul_transvection_same _ _ h]; simp [transvection]
private def entries (A : Subring R) (n : ℕ) : Subgroup (GroupN n R) where
  carrier := {g | ∀ i j, g.val i j ∈ A ∧ g.inv i j ∈ A}
  one_mem' := by
    intro i j; constructor <;> change (1 : Mat n R) i j ∈ A <;> rw [Matrix.one_apply] <;> split <;> simp
  mul_mem' := by
    rintro g k hg hk i j
    constructor
    · change (g.val * k.val) i j ∈ A; rw [Matrix.mul_apply]
      exact A.sum_mem (fun l _ => A.mul_mem (hg i l |>.1) (hk l j |>.1))
    · change (k.inv * g.inv) i j ∈ A; rw [Matrix.mul_apply]
      exact A.sum_mem (fun l _ => A.mul_mem (hk i l |>.2) (hg l j |>.2))
  inv_mem' := by rintro g hg i j; exact ⟨hg i j |>.2, hg i j |>.1⟩
private lemma diagonal_unit {g : GroupN n R} (hd : block id g) (i : Fin n) : IsUnit (g.val i i) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨g.inv i i, ?_⟩
  have e := congrArg (fun M : Mat n R => M i i) g.val_inv
  change (∑ k, g.val i k * g.inv k i) = _ at e
  rw [Finset.sum_eq_single i] at e
  · simpa using e
  · intro k _ hk
    have hp : id i ≠ id k := by simpa using (Ne.symm hk)
    rw [(hd i k hp).1]
    simp
  · simp
private lemma diagonal_inv_unit {g : GroupN n R} (hd : block id g) (i : Fin n) : IsUnit (g.inv i i) := by
  have hi : block id (g⁻¹) := by
    intro k l hkl
    have q := hd k l hkl
    exact ⟨q.2, q.1⟩
  simpa using diagonal_unit hi i
private lemma integral_entries (A : Subring R) {g : GroupN n R} (hg : integral g) :
    ∀ i j, g.val i j ∈ A ∧ g.inv i j ∈ A := by
  obtain ⟨h, hv, hi⟩ := hg; intro i j; constructor
  · rw [hv]; exact intCast_mem A _
  · rw [hi]; exact intCast_mem A _
end OMA.Proof145701
open OMA.Proof145701
 theorem OMA.solution : type_of% @OMA.S_mo_145701.main := by
  intro R _ _ hP
  obtain ⟨N, hN⟩ := hP
  let n := N + 2
  let A : Subring R := Subring.closure {r : R | IsUnit r}
  have hgen : Subgroup.closure {g : GroupN n R | integral g ∨ block id g} = ⊤ := by
    exact hN n (by dsimp [n]; omega) n id monotone_id Function.surjective_id
  have hle : Subgroup.closure {g : GroupN n R | integral g ∨ block id g} ≤ entries A n := by
    apply (Subgroup.closure_le _).mpr
    rintro g (hg | hg)
    · exact integral_entries A hg
    · intro i j; by_cases e : i = j
      · subst j; exact ⟨Subring.subset_closure (diagonal_unit hg i), Subring.subset_closure (diagonal_inv_unit hg i)⟩
      · have hp : id i ≠ id j := by simpa using e
        exact ⟨by rw [(hg i j hp).1]; exact A.zero_mem, by rw [(hg i j hp).2]; exact A.zero_mem⟩
  have htop : (⊤ : Subgroup (GroupN n R)) ≤ entries A n := by rw [← hgen]; exact hle
  apply top_unique
  intro a _
  let i : Fin n := ⟨0, by dsimp [n]; omega⟩
  let j : Fin n := ⟨1, by dsimp [n]; omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hm : elem hij a ∈ entries A n := htop trivial
  have ha := (hm i j).1
  simpa [elem, transvection, Matrix.one_apply, Matrix.single_apply, hij] using ha
