import OMAStatements.S_mse_1904065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1904065.main := by
  rintro ⟨f, -, hf⟩
  have hc : (Set.range f).Countable := Set.countable_range f
  rw [hf.range_eq] at hc
  exact Cardinal.not_countable_real hc
