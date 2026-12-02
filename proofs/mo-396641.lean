import OMAStatements.S_mo_396641
import Mathlib

namespace OMA.H396641

open OMA.S_mo_396641

noncomputable def M (n : ℕ) : MultilinearMap ℚ (fun _ : Fin n => ℚ × ℚ) (ℚ × ℚ) :=
  (LinearMap.inr ℚ ℚ ℚ).compMultilinearMap
    ((MultilinearMap.mkPiAlgebra ℚ (Fin n) ℚ).compLinearMap (fun _ => LinearMap.fst ℚ ℚ ℚ))

theorem M_apply (n : ℕ) (x : Fin n → ℚ × ℚ) : M n x = (0, ∏ i, (x i).1) := by
  simp [M]

noncomputable def mm (n : ℕ) : MultilinearMap ℚ (fun _ : Fin n => ℚ × ℚ) (ℚ × ℚ) :=
  if Even n ∧ 0 < n then M n else 0

theorem mm_fst (n : ℕ) (x : Fin n → ℚ × ℚ) : (mm n x).1 = 0 := by
  unfold mm
  split_ifs
  · rw [M_apply]
  · simp

theorem mm_zero (k : ℕ) (y : Fin k → ℚ × ℚ) (i : Fin k) (hi : (y i).1 = 0) : mm k y = 0 := by
  unfold mm
  split_ifs
  · rw [M_apply, Finset.prod_eq_zero (Finset.mem_univ i) hi]
    rfl
  · simp

theorem stash : stasheff mm := by
  intro n x
  apply Finset.sum_eq_zero
  intro r _
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  refine smul_eq_zero_of_right _ ?_
  refine mm_zero _ _ ⟨r.val, by omega⟩ ?_
  unfold insertOperation
  simp only [lt_irrefl, dif_neg, not_false_eq_true, dif_pos]
  exact mm_fst _ _

end OMA.H396641

theorem OMA.solution : type_of% @OMA.S_mo_396641.main := by
  refine ⟨ℚ, inferInstance, ℚ × ℚ, inferInstance, inferInstance, OMA.H396641.mm, ?_, ?_,
    OMA.H396641.stash, 4, by norm_num, ?_⟩
  · simp [OMA.H396641.mm]
  · intro n hn
    have : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    simp [OMA.H396641.mm, this]
  · intro h
    have h2 := congrArg (fun f => (f (fun _ => ((1 : ℚ), (0 : ℚ)))).2) h
    have he : Even 4 ∧ 0 < 4 := ⟨⟨2, rfl⟩, by norm_num⟩
    simp only [OMA.H396641.mm, if_pos he, OMA.H396641.M_apply] at h2
    simp at h2
