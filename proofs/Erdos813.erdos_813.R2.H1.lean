import OMAReductions.R_Erdos813_erdos_813_R2
import Mathlib

-- READY step Erdos813.erdos_813.R2.H1 | PR 114629 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos813_erdos_813_R2.H1 := by
  rintro ⟨a, b, C, D, ha, hb, h1, h2⟩
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  refine ⟨1 / (a : ℝ), by positivity, 1 / (b : ℝ), by positivity, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound ((C : ℝ) + 1) (Filter.Eventually.of_forall fun n => ?_)
    have hy0 : (0:ℝ) ≤ (n : ℝ) ^ (1 / 3 + 1 / (a : ℝ) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have e1 : ((n : ℝ) ^ (1 / 3 + 1 / (a : ℝ) : ℝ)) ^ (3 * a) = (n : ℝ) ^ (a + 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
      congr 1
      push_cast
      field_simp
    have hCle : C ≤ (C + 1) ^ (3 * a) := by
      calc C ≤ C + 1 := Nat.le_succ C
        _ ≤ (C + 1) ^ (3 * a) := Nat.le_self_pow (by omega) _
    have h3 : (n : ℝ) ^ (a + 3) ≤ (((C : ℝ) + 1) * (Erdos813.h n : ℝ)) ^ (3 * a) := by
      have : n ^ (a + 3) ≤ (C + 1) ^ (3 * a) * Erdos813.h n ^ (3 * a) :=
        (h1 n).trans (Nat.mul_le_mul_right _ hCle)
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this
      rw [mul_pow]
      exact this
    have h4 : ((n : ℝ) ^ (1 / 3 + 1 / (a : ℝ) : ℝ)) ^ (3 * a) ≤ (((C : ℝ) + 1) * (Erdos813.h n : ℝ)) ^ (3 * a) := by
      rw [e1]; exact h3
    have h5 := (pow_le_pow_iff_left₀ hy0 (by positivity) (by omega)).1 h4
    rw [Real.norm_of_nonneg hy0, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact h5
  · refine Asymptotics.IsBigO.of_bound ((D : ℝ) + 1) (Filter.Eventually.of_forall fun n => ?_)
    have hz0 : (0:ℝ) ≤ (n : ℝ) ^ (1 / 2 - 1 / (b : ℝ) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have e2 : ((n : ℝ) ^ (1 / 2 - 1 / (b : ℝ) : ℝ)) ^ (2 * b) = (n : ℝ) ^ (b - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
      congr 1
      push_cast [Nat.cast_sub (by omega : 2 ≤ b)]
      field_simp
    have hDle : D ≤ (D + 1) ^ (2 * b) := by
      calc D ≤ D + 1 := Nat.le_succ D
        _ ≤ (D + 1) ^ (2 * b) := Nat.le_self_pow (by omega) _
    have h3 : (Erdos813.h n : ℝ) ^ (2 * b) ≤ (((D : ℝ) + 1) * (n : ℝ) ^ (1 / 2 - 1 / (b : ℝ) : ℝ)) ^ (2 * b) := by
      rw [mul_pow, e2]
      have : Erdos813.h n ^ (2 * b) ≤ (D + 1) ^ (2 * b) * n ^ (b - 2) :=
        (h2 n).trans (Nat.mul_le_mul_right _ hDle)
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this
      exact this
    have h5 := (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by omega)).1 h3
    rw [Real.norm_of_nonneg hz0, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact h5
