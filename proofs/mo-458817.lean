import OMAStatements.S_mo_458817
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have h0 : F 0 = 1 := by
    simp [F]
  have hne : ∀ t, t ≠ 0 → F t = 0 := by
    intro t ht
    simp [F, ht]
  refine ⟨h0, ?_⟩
  intro hc
  have h1 : Filter.Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (F 0)) :=
    hc.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : (fun n : ℕ => F (1 / ((n : ℝ) + 1))) = fun _ => (0 : ℝ) := by
    funext n
    apply hne
    positivity
  rw [h2, h0] at h1
  have h3 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at h3
