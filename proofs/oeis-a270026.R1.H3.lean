import OMAReductions.R_oeis_a270026_R1
import Mathlib.Tactic

/-!
# Proof of reduction step oeis-a270026.R1.H3

Proves `OMA.R_oeis_a270026_R1.H3` (`a 32767 = 5`) by verifying that `32767` has a digit `0`
in base `5` and no digit `0` in bases `2, 3, 4`.
-/

theorem OMA.solution : OMA.R_oeis_a270026_R1.H3 := by
  classical
  have hex : ∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b 32767 := ⟨5, by decide, by decide⟩
  rw [OMA.R_oeis_a270026_R1.H3, OMA.S_oeis_a270026.a]
  split_ifs
  refine le_antisymm (@Nat.find_min' _ _ _ 5 ⟨by decide, by decide⟩) (le_of_not_gt fun hlt => ?_)
  have hspec := @Nat.find_spec _ _ ‹∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b 32767›
  rcases hspec with ⟨hb2, h0⟩
  set b := @Nat.find _ _ ‹∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b 32767›
  interval_cases b <;> exact absurd h0 (by decide)
