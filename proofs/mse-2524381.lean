import OMAStatements.S_mse_2524381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2524381.main := by
  intro f hf _ htop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htop.eventually_gt_atTop (f 0))
  have hK : IsCompact (Set.Icc (0 : ℝ) (max M 0)) := isCompact_Icc
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn ⟨0, le_rfl, le_max_right M 0⟩ (hf.mono (fun x hx => hx.1))
  rw [isMinOn_iff] at hmin
  refine ⟨x0, hx0.1, fun x hx => ?_⟩
  by_cases hxM : x ≤ max M 0
  · exact hmin x ⟨hx, hxM⟩
  · have h1 := hM x (le_trans (le_max_left M 0) (le_of_lt (not_le.mp hxM)))
    have h2 : f x0 ≤ f 0 := hmin 0 ⟨le_rfl, le_max_right M 0⟩
    linarith
