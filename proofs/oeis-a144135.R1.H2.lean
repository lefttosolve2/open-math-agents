import OMAReductions.R_oeis_a144135_R1
import Mathlib

-- READY step oeis-a144135.R1.H2 | PR 109994 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a144135

open OMA.S_oeis_a144135

lemma rec2 (m : ℕ) : a (m + 2) =
    (16 * ((m : ℚ) + 3) * a (m + 1) - ((m : ℚ) + 4) * a m) / ((m : ℚ) + 2) := by
  show gegenbauer 2 8 (m + 2) = _
  rw [gegenbauer]
  unfold a
  ring

theorem H1 : ∀ n : ℕ, 4 ≤ n →
    a n = 32 * a (n - 1) - 258 * a (n - 2) + 32 * a (n - 3) - a (n - 4) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e1 : m + 4 - 1 = m + 3 := by omega
  have e2 : m + 4 - 2 = m + 2 := by omega
  have e3 : m + 4 - 3 = m + 1 := by omega
  have e4 : m + 4 - 4 = m := by omega
  rw [e1, e2, e3, e4]
  have h4 : a (m + 4) =
      (16 * ((m : ℚ) + 5) * a (m + 3) - ((m : ℚ) + 6) * a (m + 2)) / ((m : ℚ) + 4) := by
    have := rec2 (m + 2); push_cast at this
    rw [show m + 4 = m + 2 + 2 by ring, this, show m + 2 + 1 = m + 3 by ring]; ring
  have h3 : a (m + 3) =
      (16 * ((m : ℚ) + 4) * a (m + 2) - ((m : ℚ) + 5) * a (m + 1)) / ((m : ℚ) + 3) := by
    have := rec2 (m + 1); push_cast at this
    rw [show m + 3 = m + 1 + 2 by ring, this, show m + 1 + 1 = m + 2 by ring]; ring
  have h2 := rec2 m
  have p2 : (m : ℚ) + 2 ≠ 0 := by positivity
  have p3 : (m : ℚ) + 3 ≠ 0 := by positivity
  have p4 : (m : ℚ) + 4 ≠ 0 := by positivity
  rw [h4, h3, h2]
  field_simp
  ring

open PowerSeries in
lemma key : PowerSeries.mk a * (X ^ 2 - 16 * X + 1 : PowerSeries ℚ) ^ 2 = 1 := by
  have c32 : (C (32 : ℚ) : PowerSeries ℚ) = 32 := map_ofNat C 32
  have c258 : (C (258 : ℚ) : PowerSeries ℚ) = 258 := map_ofNat C 258
  have e : PowerSeries.mk a * (X ^ 2 - 16 * X + 1 : PowerSeries ℚ) ^ 2 =
      PowerSeries.mk a - C (32 : ℚ) * (X ^ 1 * PowerSeries.mk a)
        + C (258 : ℚ) * (X ^ 2 * PowerSeries.mk a) - C (32 : ℚ) * (X ^ 3 * PowerSeries.mk a)
        + X ^ 4 * PowerSeries.mk a := by
    rw [c32, c258]; ring
  rw [e]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_one]
  rcases Nat.lt_or_ge n 4 with hn | hn
  · have a1 : a 1 = 32 := by norm_num [a, gegenbauer]
    have a2 : a 2 = 766 := by norm_num [a, gegenbauer]
    have a3 : a 3 = 16288 := by norm_num [a, gegenbauer]
    have a0 : a 0 = 1 := by norm_num [a, gegenbauer]
    interval_cases n <;> simp [a0, a1, a2, a3] <;> norm_num
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_neg (by omega)]
    have := H1 n hn
    linarith

open PowerSeries in
theorem H2 : X * PowerSeries.mk a * (X ^ 2 - 16 * X + 1 : PowerSeries ℚ) ^ 2 = X := by
  rw [mul_assoc, key, mul_one]

end LB5a144135

theorem OMA.solution : OMA.R_oeis_a144135_R1.H2 := LB5a144135.H2
