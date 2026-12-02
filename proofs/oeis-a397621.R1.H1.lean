import OMAReductions.R_oeis_a397621_R1
import Mathlib

-- Credit: @eltociear
-- With N = 2^(log2 n + 1) and L = N - n, take Q = (1+X)^L. Then Q(0) = 1, deg Q ≤ L, and over ZMod 2
-- Q·(1+X)^n = (1+X)^N = 1 + X^N (Frobenius). Since 1 ≤ L ≤ j ≤ n < N, every coefficient j in [L, n] is 0.

namespace EltQ_oeis_a397621_R1_H1

open Polynomial OMA.S_oeis_a397621

theorem key : ∀ n : ℕ, 0 < n → (2^(n.log2+1)-n) ∈ {L : ℕ | RecurrenceOrder n L} := by
  intro n hn
  have hlt : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  set N := 2 ^ (n.log2 + 1) with hN
  refine ⟨(1 + X) ^ (N - n), ?_, ?_, ?_⟩
  · simp [coeff_zero_eq_eval_zero]
  · calc ((1 + X : (ZMod 2)[X]) ^ (N - n)).natDegree ≤ (N - n) * (1 + X : (ZMod 2)[X]).natDegree :=
          natDegree_pow_le
      _ ≤ (N - n) * 1 := by
          gcongr
          exact (natDegree_add_le _ _).trans (by simp)
      _ = N - n := mul_one _
  · intro j hj1 hj2
    have hpow : (1 + X : (ZMod 2)[X]) ^ (N - n) * (1 + X) ^ n = 1 + X ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le, hN]
      have := add_pow_char_pow (p := 2) (1 : (ZMod 2)[X]) X (n.log2 + 1)
      simpa using this
    have hj0 : j ≠ 0 := by have := Nat.sub_pos_of_lt hlt; omega
    have hjN : j ≠ N := by omega
    rw [hpow, coeff_add, coeff_one, coeff_X_pow, if_neg hjN]
    split_ifs with h
    · exact absurd h hj0
    · simp

end EltQ_oeis_a397621_R1_H1

theorem OMA.solution : OMA.R_oeis_a397621_R1.H1 := EltQ_oeis_a397621_R1_H1.key
