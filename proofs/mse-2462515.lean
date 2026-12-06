import OMAStatements.S_mse_2462515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2462515.main := by
  intro f a L h
  have h1 : Filter.Tendsto (fun x : ℝ => 2 * x) (nhdsWithin (a / 2) {a / 2}ᶜ) (nhdsWithin a {a}ᶜ) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun x : ℝ => 2 * x) := by fun_prop
      have h0 := hc.tendsto (a / 2)
      rw [show (2 : ℝ) * (a / 2) = a by ring] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      intro h2
      apply hx
      linarith
  exact h.comp h1
