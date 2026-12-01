import OMAStatements.S_mse_1971626
import Mathlib

/-! If `n` is odd then `φ (2 n) = φ n`; if `n = 2 m` with `m` odd then `φ m = φ n`.
Either way a second preimage exists, so a sole preimage is divisible by four. -/

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn h
  by_contra h4
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
  · -- n = 2 k with k odd
    have hk2 : n = 2 * k := by omega
    have hko : Odd k := by
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | hj
      · exact absurd ⟨j, by omega⟩ h4
      · exact hj
    have hc : Nat.Coprime 2 k := (Nat.coprime_two_left).2 hko
    have := h k (by rw [hk2, Nat.totient_mul hc]; simp)
    omega
  · have hc : Nat.Coprime 2 n := (Nat.coprime_two_left).2 ho
    have := h (2 * n) (by rw [Nat.totient_mul hc]; simp)
    omega
