import OMAStatements.S_mo_314857
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hu h x
  have key : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) • u ((1 / ((n : ℝ) + 1)) • x) = u x := by
    intro n
    have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [h _ hc x, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have h1 : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • x) Filter.atTop
      (nhds (0 : OMA.S_mo_314857.V)) := by
    have h2' := h1.smul_const x
    rwa [zero_smul] at h2'
  have h3 : Filter.Tendsto (fun n : ℕ => u ((1 / ((n : ℝ) + 1)) • x)) Filter.atTop
      (nhds (u 0)) :=
    hu.tendsto.comp h2
  have h4 : Filter.Tendsto
      (fun n : ℕ => (1 / ((n : ℝ) + 1)) • u ((1 / ((n : ℝ) + 1)) • x)) Filter.atTop
      (nhds ((0 : ℝ) • u 0)) :=
    h1.smul h3
  rw [zero_smul] at h4
  have h5 : Filter.Tendsto (fun _ : ℕ => u x) Filter.atTop (nhds 0) :=
    h4.congr key
  exact tendsto_nhds_unique tendsto_const_nhds h5
