import OMAStatements.S_mo_378279
import Mathlib

/-!
# Basic facts about the Euler-totient sum `E x q`

`E x 1` is an empty sum, `√x ≥ 1` for `x ≥ 1`, and every term of `E x q` is nonnegative.
-/

open OMA.S_mo_378279 in
theorem OMA.solution : type_of% @OMA.S_mo_378279.main := by
  intro x hx
  refine ⟨by simp [E], Nat.sqrt_pos.mpr hx, fun q => ?_⟩
  unfold E
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · apply Finset.sum_nonneg
    intro b _
    split_ifs
    · positivity
    · exact le_rfl
  · exact le_rfl
