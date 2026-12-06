import OMAReductions.R_oeis_a270026_R1
import Mathlib

/-! In base 5 the number 32767 is `2022032`, which has a digit 0. In base 2 it is fifteen ones,
in base 3 it is `1122221121`, and in base 4 it is `13333333`, with no digit 0. -/

theorem OMA.solution : OMA.R_oeis_a270026_R1.H3 := by
  unfold OMA.R_oeis_a270026_R1.H3 OMA.S_oeis_a270026.a
  have h : ∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b 32767 := ⟨5, by norm_num, by norm_num⟩
  rw [dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, fun n hn hb => ?_⟩
  obtain ⟨h2, h0⟩ := hb
  interval_cases n <;> norm_num at h0
