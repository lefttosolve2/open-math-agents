import OMAStatements.S_oeis_a152930

-- Adapted from the recurrence and coefficient proof at
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a152930.lean
-- The amplitudes are immaterial for the recurrence. Evaluate them only at the two seeds.
open OMA.S_oeis_a152930 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a152930.main := by
  have R (k : ℕ) : a (k + 3) = 25 * a (k + 2) - a (k + 1) := by
    norm_num [a, lamb, delt, dd, aa, bb, cc, lucR, fibR, Nat.fib_add_two]
    have hs : √621 ^ 2 = 621 := Real.sq_sqrt (by norm_num)
    linear_combination (RR 2 2 * ((25 + √621) / 2) ^ k +
      SS 2 2 * ((25 - √621) / 2) ^ k) / 4 * hs
  have seeds : a 1 = 7 ∧ a 2 = 176 := by
    have h : √621 ≠ 0 := by positivity
    norm_num [a, RR, SS, lamb, delt, dd, aa, bb, cc, lucR, fibR, Nat.fib_add_two]
    rw [show 2 * ((25 + √621) * (1 / 2)) - 17 - 8 = √621 by ring]
    constructor <;> field_simp <;> ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using R k
  simp only [← map_ofNat (C (R := ℝ))]
  ext (_ | _ | _ | m) <;>
    simp only [sq, mul_sub, mul_add, mul_one, ← mul_assoc, map_add, map_sub,
      coeff_mul_C, coeff_succ_mul_X, coeff_zero_mul_X, coeff_X, coeff_mk] <;>
    norm_num [seeds.1, seeds.2, show a 0 = 0 from if_pos rfl]
  rw [R m]
  ring_nf
  rw [if_neg (by omega)]
