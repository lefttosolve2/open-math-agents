import OMAReductions.R_oeis_a400795_R1

theorem OMA.solution : OMA.R_oeis_a400795_R1.H3 := by
  rintro n (_ | q) _ hq hlt ⟨_ | m, hm⟩ hcop
  · omega
  · omega
  · simp at hm
  · rw [hm, Nat.mul_div_cancel_left _ (by omega)]
    have hm2 : 1 ≤ m := by nlinarith
    have he : 2 * n + 1 = 2 * m + 1 + 2 * (m + 1) * q := by nlinarith
    rw [Nat.add_sub_cancel, he, Nat.coprime_add_mul_right_right] at hcop
    refine ⟨by omega, by omega, ?_⟩
    change (q * (2 * m + 1) + q + (2 * m + 1) - q.gcd (2 * m + 1)) / 2 = n
    have hs : q * (2 * m + 1) + q + (2 * m + 1) = 2 * n + 1 := by nlinarith
    rw [hs, hcop.gcd_eq_one]
    omega
