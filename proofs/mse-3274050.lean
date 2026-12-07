import OMAStatements.S_mse_3274050
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3274050.main := by
  have hc : Continuous (fun x : ℝ => x ^ 5 - 3 * x) := by fun_prop
  have root : ∀ a b : ℝ, a < b → a ^ 5 - 3 * a < 1 → 1 < b ^ 5 - 3 * b →
      ∃ x ∈ Set.Ioo a b, x ^ 5 - 3 * x = 1 := by
    intro a b hab ha hb
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hab.le hc.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx, hfx⟩
  have root' : ∀ a b : ℝ, a < b → 1 < a ^ 5 - 3 * a → b ^ 5 - 3 * b < 1 →
      ∃ x ∈ Set.Ioo a b, x ^ 5 - 3 * x = 1 := by
    intro a b hab ha hb
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hab.le hc.continuousOn ⟨hb, ha⟩
    exact ⟨x, hx, hfx⟩
  obtain ⟨x1, hx1, e1⟩ := root (-2) (-1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x2, hx2, e2⟩ := root' (-1) 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x3, hx3, e3⟩ := root 1 2 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨x3, hx3, e3⟩, x1, x2, x3, by linarith [hx1.2, hx2.1], by linarith [hx2.2, hx3.1], e1, e2, e3⟩
