import OMAStatements.S_mse_1796796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1796796.main := by
  intro g a M h
  rw [Metric.tendsto_nhdsWithin_nhds] at h
  obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
  refine ⟨δ, hδ, fun x hx1 hx2 => ?_⟩
  have hx : x ∈ ({a}ᶜ : Set ℝ) := by
    intro hxa
    rw [Set.mem_singleton_iff] at hxa
    rw [hxa, sub_self, abs_zero] at hx1
    exact lt_irrefl 0 hx1
  have h1 := hd hx (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at h1
  have h2 := abs_sub_abs_le_abs_sub (g x) M
  linarith
