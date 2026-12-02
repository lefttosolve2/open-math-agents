import OMAStatements.S_mse_871266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_871266.main := by
  intro n a b c _ h1 h2
  have hc : Continuous (fun r : ℝ => (c + r) ^ n) := by fun_prop
  have hmem : (fun r : ℝ => (c + r) ^ n) ⁻¹' Set.Ioo a b ∈ nhds (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by simpa using h1) (by simpa using h2))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  exact ⟨δ, hδ, fun r hr => hball (by simpa [Real.dist_eq] using hr)⟩
