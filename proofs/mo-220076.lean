import OMAStatements.S_mo_220076
import Mathlib

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_220076.main := by
  intro X r C R hr hC hR
  have : Tendsto (fun t => C * Real.exp (r * t)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)).const_mul C
  obtain ⟨T, hT⟩ := eventually_atTop.1 (this.eventually (gt_mem_nhds (by linarith : (0:ℝ) < -r/8)))
  refine ⟨max T 0, le_max_right _ _, fun t ht x => ?_⟩
  have := (le_abs_self _).trans (hR t ((le_max_right _ _).trans ht) x)
  have := hT t ((le_max_left _ _).trans ht)
  have h : 4 * R t x - 3 * r ≤ r / 2 := by linarith
  exact ⟨h, fun q _ d l hq _ hd => by nlinarith [mul_le_mul_of_nonneg_right h hq]⟩
