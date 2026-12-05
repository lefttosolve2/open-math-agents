import OMAStatements.S_mo_212540
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_212540.main := fun w c hw h1 h2 => by
  have hmem : ∀ ε > 0, ∃ t, t ∈ {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)}
      ∧ t < ε := by
    intro ε hε
    obtain ⟨t, ht0, htε, hwt⟩ := h1 ε hε
    obtain ⟨s, hs, hws⟩ := h2 t ht0
    refine ⟨t, ⟨ht0, ?_⟩, htε⟩
    rw [hwt, abs_zero, mul_zero]
    have hbdd : BddAbove (w '' Set.Icc (0 : ℝ) t) := (isCompact_Icc.image hw).bddAbove
    exact lt_of_lt_of_le hws (le_csSup hbdd ⟨s, hs, rfl⟩)
  apply le_antisymm
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨t, ht, htε⟩ := hmem ε hε
    have hbdd : BddBelow {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} :=
      ⟨0, fun x hx => hx.1.le⟩
    linarith [csInf_le hbdd ht]
  · obtain ⟨t, ht, _⟩ := hmem 1 one_pos
    exact le_csInf ⟨t, ht⟩ (fun x hx => hx.1.le)
