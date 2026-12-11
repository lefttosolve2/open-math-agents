import OMAStatements.S_mse_2169797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2169797.main := by
  intro A hne hbdd hnot ε hε hfin
  have key : ∀ c, c < sSup A → sSup A - ε ≤ c → ∃ a ∈ A ∩ Set.Ioo (sSup A - ε) (sSup A), c < a := by
    intro c hc hc'
    obtain ⟨a, haA, hca⟩ := exists_lt_of_lt_csSup hne hc
    have hle : a ≤ sSup A := le_csSup hbdd haA
    have hne' : a ≠ sSup A := fun h => hnot (h ▸ haA)
    exact ⟨a, ⟨haA, by linarith, lt_of_le_of_ne hle hne'⟩, hca⟩
  rcases (A ∩ Set.Ioo (sSup A - ε) (sSup A)).eq_empty_or_nonempty with h | h
  · obtain ⟨a, ha, -⟩ := key (sSup A - ε) (by linarith) le_rfl
    rw [h] at ha
    simp at ha
  · have hmem := h.csSup_mem hfin
    obtain ⟨a, ha, hlt⟩ := key _ hmem.2.2 hmem.2.1.le
    have := le_csSup hfin.bddAbove ha
    linarith
