import OMAReductions.R_oeis_a087952_R1

/- Searching along the progression makes forty offsets sufficient. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a087952_R1.H1 := by
  have h : ∀ n < 251, 1 < n → ∃ d < 40,
      let p := n * (n + d) + 1
      1 < p ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 ∧
      p < (2 * n + 1) ^ 2 ∧ Nat.gcd p (2 * n).factorial = 1 := by decide +kernel
  intro n hn hl
  obtain ⟨d, -, hp, hm, ha, hb, htop, hg⟩ := h n (by omega) hl
  refine ⟨n * (n + d) + 1, ?_, hm, ha, hb⟩
  have hf := (Nat.coprime_factorial_iff (ne_of_gt hp)).mp
    (Nat.coprime_iff_gcd_eq_one.mpr hg)
  by_contra hc
  exact (not_lt_of_ge (Nat.pow_le_pow_left (Nat.succ_le_of_lt hf) 2))
    ((Nat.minFac_sq_le_self (by omega) hc).trans_lt htop)
