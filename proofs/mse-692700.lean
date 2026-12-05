import OMAStatements.S_mse_692700
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_692700.main := by
  intro k f hf hu hl y
  obtain ⟨a, ha⟩ := hl y
  obtain ⟨b, hb⟩ := hu y
  obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ a) (Set.mem_univ b)
    hf.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, hx⟩
