import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1
import Mathlib

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1.H2 := by
  intro m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨(2 * m + 1) / (2 * m), ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · filter_upwards [eventually_ge_atTop (2 * m * (m + 1))] with i hi
    intro j N hN hij hji hNe
    have hj : 2 * m ≤ j := by
      have hmul : (m + 1) * (2 * m) ≤ (m + 1) * j :=
        calc (m + 1) * (2 * m) = 2 * m * (m + 1) := by ring
          _ ≤ i := hi
          _ ≤ (m + 1) * j := hij
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hlog1 : Real.log (N : ℝ) ≤ (2 : ℝ) ^ (m * j) :=
      (Real.log_le_iff_le_exp hNR).mpr hNe
    have hc0 : (0 : ℝ) ≤ (2 * m + 1) / (2 * m) := by positivity
    calc Real.log (N : ℝ) ^ ((2 * (m : ℝ) + 1) / (2 * m))
        ≤ ((2 : ℝ) ^ (m * j)) ^ ((2 * (m : ℝ) + 1) / (2 * m)) :=
          Real.rpow_le_rpow hlog0 hlog1 hc0
      _ = (2 : ℝ) ^ (((m * j : ℕ) : ℝ) * ((2 * (m : ℝ) + 1) / (2 * m))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((i : ℕ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have e : ((m * j : ℕ) : ℝ) * ((2 * (m : ℝ) + 1) / (2 * m)) =
              ((2 * (m : ℝ) * j + j)) / 2 := by
            first | (push_cast; field_simp; done) | (push_cast; field_simp; ring)
          rw [e]
          have h1 : ((m + 1) * j : ℕ) ≤ i + m := hji
          have h2 : ((m + 1) * j : ℝ) ≤ i + m := by exact_mod_cast h1
          have h3 : (2 * m : ℝ) ≤ j := by exact_mod_cast hj
          nlinarith
      _ = (2 : ℝ) ^ i := Real.rpow_natCast 2 i
