import OMAReductions.R_oeis_a293658_R1
import Mathlib

/-!
`3121` is `44441` in base 5; its rotations are `3121, 3109, 3049, 2749, 1249`, all prime,
and its digits `1` and `4` differ.
-/

theorem OMA.solution : OMA.R_oeis_a293658_R1.H1 := by
  change OMA.S_oeis_a293658.IsCircularPrime 3121 ∧ ¬ OMA.S_oeis_a293658.HasEqualDigits 3121
  have hd : Nat.digits 5 3121 = [1, 4, 4, 4, 4] := by norm_num
  refine ⟨?_, ?_⟩
  · intro k
    change (Nat.ofDigits 5 ((Nat.digits 5 3121).rotate k)).Prime
    rw [hd, ← List.rotate_mod]
    have hk : k % ([1, 4, 4, 4, 4] : List ℕ).length < 5 := Nat.mod_lt _ (by norm_num)
    generalize k % ([1, 4, 4, 4, 4] : List ℕ).length = j at hk
    interval_cases j
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits]
  · intro h
    change ∀ d ∈ Nat.digits 5 3121, ∀ e ∈ Nat.digits 5 3121, d = e at h
    have := h 1 (by rw [hd]; simp) 4 (by rw [hd]; simp)
    omega
