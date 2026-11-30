import OMAReductions.R_oeis_a282290_R1
import Mathlib

/-!
For each n from 9 to 200 the list below records a proper prime power u ≤ n such that n - u is
squarefree and greater than 1; such a u is counted by `a n`. The conditions are confirmed by
kernel evaluation.
-/

namespace A282290Small

open OMA.S_oeis_a282290

def us : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 9, 8, 4, 4, 9, 4, 4, 4, 9, 4, 8, 4, 9, 4, 4, 4, 9, 8, 4,
  8, 9, 4, 4, 4, 25, 4, 4, 4, 9, 4, 4, 4, 9, 4, 4, 4, 9, 8, 4, 4, 9, 16, 8, 4, 9, 4, 16, 4, 9,
  4, 4, 4, 9, 4, 4, 8, 9, 4, 4, 4, 25, 4, 4, 4, 9, 4, 4, 8, 9, 4, 4, 4, 25, 8, 4, 4, 9, 4, 4, 4,
  9, 4, 8, 4, 9, 4, 4, 4, 9, 4, 8, 8, 9, 4, 4, 4, 25, 4, 4, 4, 9, 4, 4, 4, 9, 4, 4, 4, 9, 8, 4,
  4, 9, 16, 4, 4, 9, 16, 8, 4, 9, 4, 4, 4, 9, 4, 4, 8, 9, 4, 4, 4, 25, 4, 4, 4, 9, 4, 4, 8, 9,
  4, 8, 4, 25, 8, 4, 4, 9, 4, 4, 4, 9, 4, 8, 4, 9, 4, 4, 4, 9, 8, 4, 8, 9, 4, 4, 9, 25, 4, 4, 4,
  25, 4, 4, 4, 9, 4, 4, 4, 9, 8, 4, 4, 9, 4, 4, 4, 9]

theorem check : ∀ n : ℕ, n ≤ 200 → 8 < n →
    us.getD n 0 ≤ n ∧ IsProperPrimePow (us.getD n 0) ∧ IsSquarefreeGtOne (n - us.getD n 0) := by
  decide +kernel

end A282290Small

open OMA.S_oeis_a282290 in
theorem OMA.solution : OMA.R_oeis_a282290_R1.H1 := by
  intro n hn h8
  obtain ⟨hle, hp, hs⟩ := A282290Small.check n hn h8
  unfold a
  exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hs⟩⟩
