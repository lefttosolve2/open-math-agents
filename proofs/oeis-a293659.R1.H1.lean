import OMAReductions.R_oeis_a293659_R1
import Mathlib

/-!
`211` is `551` in base 6; its rotations are `211, 71, 191`, all prime,
and its digits `1` and `5` differ.
-/

theorem OMA.solution : OMA.R_oeis_a293659_R1.H1 := by
  change OMA.S_oeis_a293659.IsCircularPrime 211 ∧ ¬ OMA.S_oeis_a293659.HasEqualDigits 211
  have hd : Nat.digits 6 211 = [1, 5, 5] := by norm_num
  refine ⟨?_, ?_⟩
  · intro k
    change (Nat.ofDigits 6 ((Nat.digits 6 211).rotate k)).Prime
    rw [hd, ← List.rotate_mod]
    have hk : k % ([1, 5, 5] : List ℕ).length < 3 := Nat.mod_lt _ (by norm_num)
    generalize k % ([1, 5, 5] : List ℕ).length = j at hk
    interval_cases j
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits]
  · intro h
    change ∀ d ∈ Nat.digits 6 211, ∀ e ∈ Nat.digits 6 211, d = e at h
    have := h 1 (by rw [hd]; simp) 5 (by rw [hd]; simp)
    omega
