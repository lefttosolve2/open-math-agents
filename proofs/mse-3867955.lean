import OMAStatements.S_mse_3867955
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3867955.main := by
  intro α A B h
  ext x
  simp only [Set.mem_diff]
  constructor
  · rintro ⟨hx, hn⟩
    by_contra hb
    exact hn ⟨hx, hb⟩
  · intro hb
    exact ⟨h hb, fun hh => hh.2 hb⟩
