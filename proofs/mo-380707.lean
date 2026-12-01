import OMAStatements.S_mo_380707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380707.main := by
  intro α β ha hi he
  constructor
  · by_contra! h
    have hp : 0 ≤ 1 / β := by positivity
    linarith
  · rintro ⟨q, rfl⟩
    apply hi
    refine ⟨-(q + 1 / q), ?_⟩
    push_cast
    linarith