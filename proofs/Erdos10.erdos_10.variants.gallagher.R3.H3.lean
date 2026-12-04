import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R3
import Mathlib

-- READY step Erdos10.erdos_10.variants.gallagher.R3.H3 | PR 126460 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R3.H3 := by
  intro C ε hC hε
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 2 (by norm_num)
  have h2 : Filter.Tendsto (fun k : ℕ => (2 * (k : ℝ))) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have h3 := (h1.comp h2).const_mul (8 * C * Real.log 2 ^ 2)
  rw [mul_zero] at h3
  have h4 := (tendsto_order.1 h3).2 ε hε
  obtain ⟨k, hk, hk1⟩ := (h4.and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨k, hk1, ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have heq : 8 * C * Real.log (2 * (k : ℝ)) ^ 2 * Real.log 2 ^ 2 / (k : ℝ) =
      8 * C * Real.log 2 ^ 2 * (Real.log (2 * (k : ℝ)) ^ 2 / (1 / 2 * (2 * (k : ℝ)) + 0)) := by
    field_simp
    ring
  rw [heq]
  exact le_of_lt hk
