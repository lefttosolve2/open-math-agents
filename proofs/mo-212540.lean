import OMAStatements.S_mo_212540
import Mathlib

open OMA.S_mo_212540

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hp
  set S := {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0:ℝ) t)} with hS
  have hmem : ∀ ε > 0, ∃ t ∈ S, t < ε := by
    intro ε hε
    obtain ⟨t, ht0, htε, hwt⟩ := hz ε hε
    obtain ⟨s, hs, hws⟩ := hp t ht0
    have hbdd : BddAbove (w '' Set.Icc 0 t) := (isCompact_Icc.image hw).bddAbove
    have : w s ≤ sSup (w '' Set.Icc 0 t) := le_csSup hbdd ⟨s, hs, rfl⟩
    refine ⟨t, ⟨ht0, ?_⟩, htε⟩
    rw [hwt, abs_zero, mul_zero]
    linarith
  have hne : S.Nonempty := by
    obtain ⟨t, ht, _⟩ := hmem 1 one_pos
    exact ⟨t, ht⟩
  have hbb : BddBelow S := ⟨0, fun t ht => ht.1.le⟩
  apply le_antisymm
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨t, ht, htε⟩ := hmem ε hε
    have := csInf_le hbb ht
    linarith
  · exact le_csInf hne (fun t ht => ht.1.le)
