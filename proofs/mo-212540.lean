import OMAStatements.S_mo_212540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hp
  have key : ∀ ε > 0, ∃ t, t < ε ∧
      t ∈ {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} := by
    intro ε hε
    obtain ⟨t, ht0, htε, hwt⟩ := hz ε hε
    refine ⟨t, htε, ht0, ?_⟩
    obtain ⟨s, hs, hws⟩ := hp t ht0
    have hbdd : BddAbove (w '' Set.Icc (0 : ℝ) t) := (isCompact_Icc.image hw).bddAbove
    have hle : w s ≤ sSup (w '' Set.Icc (0 : ℝ) t) :=
      le_csSup hbdd (Set.mem_image_of_mem w hs)
    rw [hwt, abs_zero, mul_zero]
    exact lt_of_lt_of_le hws hle
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} :=
    ⟨0, fun t ht => ht.1.le⟩
  obtain ⟨t1, _, ht1⟩ := key 1 one_pos
  apply le_antisymm
  · by_contra h
    obtain ⟨t, htε, htA⟩ := key _ (not_le.mp h)
    exact absurd (csInf_le hbdd htA) (not_le.mpr htε)
  · exact le_csInf ⟨t1, ht1⟩ (fun t ht => ht.1.le)
