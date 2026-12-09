import OMAReductions.R_oeis_a308691_R1

open OMA.S_oeis_a308691

theorem OMA.solution : OMA.R_oeis_a308691_R1.H1 := by
  intro j _ hj hz
  have digits (k : ℕ) : len k = Nat.log 10 (2^k) + 1 :=
    Nat.length_digits 10 (2^k) (by decide) (by positivity)
  have len_le : len j ≤ 69 := by
    rw [← OMA.R_oeis_a308691_R1.len_229, digits, digits]
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hj)) 1
  have len_pos : 0 < len j := by rw [digits]; omega
  have den : (0 : ℚ) < len j := by exact_mod_cast len_pos
  have width : (len j : ℚ) ≤ 69 := by exact_mod_cast len_le
  have count : (1 : ℚ) ≤ zeros j := by exact_mod_cast (show 1 ≤ zeros j from hz)
  exact (div_le_div_iff₀ (by norm_num) den).mpr (by linarith)
