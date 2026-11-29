import OMAReductions.R_oeis_a293657_R1
import Mathlib

/-!
`1013` has base-4 digits `[1, 1, 3, 3, 3]` (least significant first); its rotations are
`1013, 509, 383, 863, 983`, all prime, and its digits `1` and `3` differ.
-/

theorem OMA.solution : OMA.R_oeis_a293657_R1.H1 := by
  change OMA.S_oeis_a293657.IsCircularPrime 1013 ∧ ¬ OMA.S_oeis_a293657.HasEqualDigits 1013
  have hd : Nat.digits 4 1013 = [1, 1, 3, 3, 3] := by norm_num
  refine ⟨?_, ?_⟩
  · intro k
    unfold OMA.S_oeis_a293657.IsCircularPrime at *
    rw [hd, ← List.rotate_mod]
    have hk : k % ([1, 1, 3, 3, 3] : List ℕ).length < 5 := Nat.mod_lt _ (by norm_num)
    generalize k % ([1, 1, 3, 3, 3] : List ℕ).length = j at hk
    interval_cases j
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits]
  · intro h
    have := h 1 (by rw [hd]; simp) 3 (by rw [hd]; simp)
    omega
