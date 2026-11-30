import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H2_R1
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1.H1 := by
  intro s C h
  set u : ℕ → ℝ := fun n => (s n : ℝ) / 2 ^ n + (C : ℝ) / 2 ^ n with hu
  have hanti : Antitone u := by
    apply antitone_nat_of_succ_le
    intro n
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hc : (s (n + 1) : ℝ) ≤ 2 * s n + C := by exact_mod_cast h n
    simp only [hu]
    rw [← add_div, ← add_div, pow_succ, div_le_div_iff₀ (by positivity) h2]
    nlinarith [mul_le_mul_of_nonneg_right hc h2.le]
  have hbdd : BddBelow (Set.range u) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [hu]
    positivity
  have hv : Tendsto (fun n : ℕ => (C : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C : ℝ)
    simpa [div_eq_mul_inv, one_div, inv_pow] using this
  refine ⟨⨅ i, u i, ?_⟩
  have := (tendsto_atTop_ciInf hanti hbdd).sub hv
  simpa [hu] using this
