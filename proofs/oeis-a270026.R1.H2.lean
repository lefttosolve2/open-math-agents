import OMAReductions.R_oeis_a270026_R1
import Mathlib.Tactic

/-!
# Proof of reduction step oeis-a270026.R1.H2

Proves `OMA.R_oeis_a270026_R1.H2` (`a 7 = 7`) by verifying that `7` has a digit `0` in base `7`
and no digit `0` in bases `2 ≤ b < 7`.
-/

theorem OMA.solution : OMA.R_oeis_a270026_R1.H2 := by
  classical
  have hex : ∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b 7 := ⟨7, by decide, by decide⟩
  rw [OMA.R_oeis_a270026_R1.H2, OMA.S_oeis_a270026.a]
  split_ifs
  refine le_antisymm (@Nat.find_min' _ _ _ 7 ⟨by decide, by decide⟩) (le_of_not_gt fun hlt => ?_)
  have hspec := @Nat.find_spec _ _ ‹∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b 7›
  rcases hspec with ⟨hb2, h0⟩
  set b := @Nat.find _ _ ‹∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b 7›
  interval_cases b <;> exact absurd h0 (by decide)
