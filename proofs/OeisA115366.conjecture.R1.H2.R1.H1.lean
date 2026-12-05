import OMAReductions.R_OeisA115366_conjecture_R1_H2_R1

open Filter OeisA115366

theorem OMA.solution : OMA.R_OeisA115366_conjecture_R1_H2_R1.H1 := by
  intro h
  obtain ⟨N₀, hN⟩ := h
  refine ⟨1.77, 1.78, le_rfl, le_rfl, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have h10 : 3 ≤ 10 ^ n := by
    have : 10 ^ 1 ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
    omega
  have hpc_pos : 0 < Nat.primeCounting' (10 ^ n) := by
    have h2lt : 2 < 10 ^ n := by omega
    have hle : Nat.primeCounting' 3 ≤ Nat.primeCounting' (10 ^ n) :=
      Nat.monotone_primeCounting' h10
    have h3 : 0 < Nat.primeCounting' 3 := by decide
    omega
  have hpc_posR : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := by exact_mod_cast hpc_pos
  obtain ⟨hlow, hhigh⟩ := hN n hnN
  have hlowR : 177 * (Nat.primeCounting' (10 ^ n) : ℝ) ≤ 100 * (a n : ℝ) := by exact_mod_cast hlow
  have hhighR : 100 * (a n : ℝ) ≤ 178 * (Nat.primeCounting' (10 ^ n) : ℝ) := by exact_mod_cast hhigh
  constructor
  · rw [le_div_iff₀ hpc_posR]
    linarith
  · rw [div_le_iff₀ hpc_posR]
    linarith
