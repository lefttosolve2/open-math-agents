import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1

-- Step Mathoverflow75792.complexity_two_pow.R2.H1.R1.H1
-- Credit: @shingokmg
-- Method: the Selfridge/Selberg bound m^3 ≤ 3^k for numbers reachable with k ones (reproduced
-- from the merged step Mathoverflow75792.complexity_two_pow.R1.H2.R1.H1 by @ehsanmok, after the
-- key lemma of proofs/Mathoverflow75792.complexity_three_pow.lean by Deldor14) gives
-- 8^n ≤ 3^k ≤ 3^(2n-1), false for 1 ≤ n ≤ 9.

open Mathoverflow75792

namespace OMA.P_MO75792_R2_H1_R1_H1

lemma selberg (m k : ℕ) (h : Reachable m k) : m ^ 3 ≤ 3 ^ k := by
  have one (y B : ℕ) (h : (y + 1) ^ 3 ≤ B * 3) : (y + 2) ^ 3 ≤ B * 9 := by
    rcases y with _ | _ | y <;> first | omega | nlinarith [Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]
  induction h with
  | one => decide
  | mul _ _ h1 h2 => rw [mul_pow, pow_add]; exact Nat.mul_le_mul h1 h2
  | @add x y a b hx hy h1 h2 =>
    obtain ⟨x, a, rfl, rfl⟩ := hx.dec
    obtain ⟨y, b, rfl, rfl⟩ := hy.dec
    have := Nat.one_le_pow a 3 (by decide)
    have := Nat.one_le_pow b 3 (by decide)
    rw [pow_add 3 (a + 1), pow_succ 3 a, pow_succ 3 b] at *
    generalize 3 ^ a = A at *
    generalize 3 ^ b = B at *
    rcases x with _ | x
    · nlinarith [one y B h2]
    rcases y with _ | y
    · nlinarith [one _ A h1]
    nlinarith [Nat.mul_le_mul h1 h2, Nat.pow_le_pow_left (show x + 1 + 1 + (y + 1 + 1) ≤ (x + 1 + 1) * (y + 1 + 1) by nlinarith) 3]

end OMA.P_MO75792_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1.H1 := by
  intro n hn hn9 k hk hr
  have h1 := OMA.P_MO75792_R2_H1_R1_H1.selberg _ _ hr
  have h2 : 3 ^ k ≤ 3 ^ (2 * n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 := h1.trans h2
  rw [← pow_mul] at h3
  interval_cases n <;> norm_num at h3
