import OMAReductions.R_oeis_a270026_R1
import Mathlib

/-! In base 7 the number 7 is written `10`, and in bases 2 to 6 it is `111`, `21`, `13`, `12`, `11`,
with no digit 0. -/

theorem OMA.solution : OMA.R_oeis_a270026_R1.H2 := by
  unfold OMA.R_oeis_a270026_R1.H2 OMA.S_oeis_a270026.a
  have h : ∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b 7 := ⟨7, by norm_num, by norm_num⟩
  rw [dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, fun n hn hb => ?_⟩
  obtain ⟨h2, h0⟩ := hb
  interval_cases n <;> norm_num at h0
