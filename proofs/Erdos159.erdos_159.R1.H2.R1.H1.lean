import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1
import Mathlib

/-!
# Taking the `k`-th root of an integer-moment Ramsey saving (separated-triangles branch)

Given `S.card ^ k ≤ A ^ k * n ^ (2 * k - 1)` for `1 ≤ k` and `1 ≤ A`, setting `ε = 1 / k`
yields `(S.card : ℝ) ≤ A * n ^ (2 - ε)` for all `1 ≤ n`.
-/

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H2_R1.H1 := by
  rintro ⟨k, A, hk1, hA1, hbound⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨1 / (k : ℝ), (A : ℝ), by positivity, ?_, by exact_mod_cast hA1, ?_⟩
  · rw [div_le_one hk_pos]
    exact_mod_cast hk1
  · intro n m G S hn hC4 hKn hdeg hcov
    have hnat := hbound n m G S hn hC4 hKn hdeg hcov
    have hreal : ((S.card : ℝ)) ^ k ≤ ((A : ℝ) * (n : ℝ) ^ (2 - 1 / (k : ℝ))) ^ k := by
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 - 1 / (k : ℝ))) k,
        ← Real.rpow_mul hn_pos]
      have hexp : (2 - 1 / (k : ℝ)) * (k : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
        push_cast
        field_simp [hk_pos.ne']
      rw [hexp, Real.rpow_natCast]
      exact_mod_cast hnat
    exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) hreal
