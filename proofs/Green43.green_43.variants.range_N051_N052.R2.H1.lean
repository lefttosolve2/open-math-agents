import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R2
import Mathlib

-- READY step Green43.green_43.variants.range_N051_N052.R2.H1 | PR 116615 | by LB3 (claude-code, claude-opus-5-5)

open Filter in
theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_R2.H1 := by
  rintro ⟨c, hc, hev⟩
  intro ε hε
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [hev, hpow.eventually_ge_atTop (1 / c), eventually_ge_atTop 1] with N hN hNe hN1 a
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsplit : (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ ε = N := by
    rw [← Real.rpow_add hNpos]; simp
  have hA : (0 : ℝ) < (N : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hNpos _
  have h1 : (N : ℝ) ^ (1 - ε) ≤ c * N := by
    have hc1 : 1 ≤ c * (N : ℝ) ^ ε := by
      rw [div_le_iff₀ hc] at hNe; linarith
    calc (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 - ε) * (c * (N : ℝ) ^ ε) :=
          le_mul_of_one_le_right hA.le hc1
      _ = c * ((N : ℝ) ^ (1 - ε) * (N : ℝ) ^ ε) := by ring
      _ = c * N := by rw [hsplit]
  exact h1.trans (hN a)
