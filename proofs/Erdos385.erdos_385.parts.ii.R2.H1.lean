import OMAReductions.R_Erdos385_erdos_385_parts_ii_R2
import Mathlib

-- READY step Erdos385.erdos_385.parts.ii.R2.H1 | PR 116094 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos385_erdos_385_parts_ii_R2.H1 := by
  intro h
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [h M] with n hn
  obtain ⟨m, hm, hmn, hle⟩ := hn
  have hF : m + m.minFac ≤ Erdos385.F n := by
    unfold Erdos385.F
    refine le_csSup ⟨2 * n, ?_⟩ ?_
    · rintro x ⟨m', hm'n, hm'c, rfl⟩
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · subst h0; simp only [Nat.minFac_zero]; omega
      · have := Nat.minFac_le h0; omega
    · exact ⟨m, hmn, hm, rfl⟩
  omega
