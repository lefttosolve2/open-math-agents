import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2.H2 := by
  intro b C c ε hb hC hc hε
  have hlogb : 0 < Real.log b := Real.log_pos hb
  -- Actually simpler: use real.exp(u) >= u^n / n! for natural n > 2 / eps!
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hn
    have : (0 : ℝ) < 2 / ε := by positivity
    linarith
  have hexp_gt : 2 < (n : ℝ) * ε := by
    rwa [div_lt_iff₀ hε] at hn
  have htend : Tendsto (fun j : ℕ => (j : ℝ) ^ ((n : ℝ) * ε - 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  let K : ℝ := C * (n.factorial : ℝ) / ((c * (Real.log b) ^ ε) ^ n)
  filter_upwards [htend.eventually_gt_atTop K, eventually_ge_atTop 1] with j hj hj1
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hbase_pos : 0 < c * (Real.log b) ^ ε := by positivity
  set u : ℝ := c * ((j : ℝ) * Real.log b) ^ ε
  have hu_pos : 0 < u := by positivity
  have hu_eq : u = (c * (Real.log b) ^ ε) * (j : ℝ) ^ ε := by
    dsimp [u]
    rw [Real.mul_rpow hj_pos.le hlogb.le]
    ring
  have hexp_lb : u ^ n / (n.factorial : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu_pos.le n
  have hun : u ^ n = (c * (Real.log b) ^ ε) ^ n * (j : ℝ) ^ ((n : ℝ) * ε) := by
    rw [hu_eq, mul_pow, ← Real.rpow_natCast ((j : ℝ) ^ ε) n, ← Real.rpow_mul hj_pos.le, mul_comm ε]
  have hsplit : (j : ℝ) ^ ((n : ℝ) * ε) = (j : ℝ) ^ 2 * (j : ℝ) ^ ((n : ℝ) * ε - 2) := by
    rw [← Real.rpow_natCast (j : ℝ) 2, ← Real.rpow_add hj_pos]
    congr 1; push_cast; ring
  have hK_lt : C * (n.factorial : ℝ) < (c * (Real.log b) ^ ε) ^ n * (j : ℝ) ^ ((n : ℝ) * ε - 2) := by
    dsimp [K] at hj
    rw [div_lt_iff₀ (by positivity)] at hj; linarith
  have hCj2 : C * (j : ℝ) ^ 2 ≤ Real.exp u := by
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h1 : C * (j : ℝ) ^ 2 ≤ u ^ n / (n.factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos, hun, hsplit]
      have hj2_pos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
      have := mul_lt_mul_of_pos_right hK_lt hj2_pos
      linarith
    exact h1.trans hexp_lb
  rw [show -c * ((j : ℝ) * Real.log b) ^ ε = -u by dsimp [u]; ring, Real.exp_neg]
  have hpos_e : 0 < Real.exp u := Real.exp_pos u
  have hj2_pos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hpos_e, inv_mul_eq_div, le_div_iff₀ hj2_pos]
  linarith
