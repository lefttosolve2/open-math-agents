import OMAStatements.S_mse_3065637
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3065637.main := by
  intro x y a b hx0 hx1 hy0 hy1 ha hb h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rcases le_total x y with hxy | hxy
  · refine ⟨min y (x + a), ⟨le_min hy0 (by linarith), le_trans (min_le_left _ _) hy1⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    all_goals rcases min_cases y (x + a) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  · refine ⟨max y (x - a), ⟨le_trans hy0 (le_max_left _ _), max_le hy1 (by linarith)⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    all_goals rcases max_cases y (x - a) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
