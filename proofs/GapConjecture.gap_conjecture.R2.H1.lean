import OMAReductions.R_GapConjecture_gap_conjecture_R2

-- Step GapConjecture.gap_conjecture.R2.H1: hypothesis H1 of reduction GapConjecture.gap_conjecture.R2
-- Credit: @ryanchard
-- Bridge: from n ≤ (log₃ g)^2 with n ≥ 1 we get exp(√n) ≤ exp(log₃ g) ≤ 3^(log₃ g) ≤ g.

open Filter

lemma OMA.gap_bridge_aux (n g : ℕ) (hn : 1 ≤ n) (h : n ≤ Nat.log 3 g ^ 2) :
    Real.exp (Real.sqrt (n : ℝ)) ≤ (g : ℝ) := by
  set L := Nat.log 3 g with hL
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0] at h; omega
    · exact h0
  have hg : g ≠ 0 := by
    intro h0
    rw [h0, Nat.log_zero_right] at hL
    omega
  have hpow : 3 ^ L ≤ g := Nat.pow_log_le_self 3 hg
  have hsq : Real.sqrt (n : ℝ) ≤ (L : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast h
  have h1 : Real.exp (Real.sqrt (n : ℝ)) ≤ Real.exp (L : ℝ) := Real.exp_le_exp.mpr hsq
  have h2 : Real.exp (L : ℝ) ≤ (3 : ℝ) ^ L := by
    rw [← Real.exp_one_pow]
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    have := Real.exp_one_lt_d9
    linarith
  have h3 : ((3 : ℝ) ^ L) ≤ (g : ℝ) := by exact_mod_cast hpow
  linarith

theorem OMA.solution : OMA.R_GapConjecture_gap_conjecture_R2.H1 := by
  intro hcore G _ S hS hgen hsup
  obtain ⟨C, hC, hev⟩ := hcore G S hS hgen hsup
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn h1
  exact OMA.gap_bridge_aux n _ h1 hn
