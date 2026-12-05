import OMAStatements.S_mo_458178
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_458178.main := by
  intro Level lt U h
  obtain ⟨e⟩ := h
  exact U.botElim₁ (e U.topIntro₀)
