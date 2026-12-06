import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1.H2 := by
  intro c ε hc hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 3 ≤ ε * n := by
    refine ⟨⌈3 / ε⌉₊, ?_⟩
    have := Nat.le_ceil (3 / ε)
    rw [div_le_iff₀ hε] at this
    linarith
  have hcn : 0 < c ^ n := pow_pos hc n
  have hfn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set K : ℝ := 8 * n.factorial / c ^ n with hK
  have hKpos : 0 < K := by positivity
  refine ⟨8 + K, by positivity, ?_⟩
  intro x hx
  have hE : 0 < Real.exp (-c * x ^ ε) := Real.exp_pos _
  by_cases hx1 : x ≤ 1
  · have h1 : Real.exp (-c * x ^ ε) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ x ^ ε := Real.rpow_nonneg hx ε
      nlinarith
    have h2 : (x + 1) ^ 3 ≤ 8 := by nlinarith [sq_nonneg x]
    have h3 : (0 : ℝ) ≤ (x + 1) ^ 3 := by positivity
    calc Real.exp (-c * x ^ ε) * (x + 1) ^ 3 ≤ 1 * 8 := mul_le_mul h1 h2 h3 zero_le_one
      _ ≤ 8 + K := by linarith
  · rw [not_le] at hx1
    have hx0 : 0 < x := by linarith
    have hxe : 0 ≤ x ^ ε := Real.rpow_nonneg hx ε
    have hexp := Real.pow_div_factorial_le_exp (c * x ^ ε) (by positivity) n
    have hpow : (c * x ^ ε) ^ n = c ^ n * x ^ (ε * n) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ ε) n, ← Real.rpow_mul hx]
    have hx3 : x ^ (3 : ℕ) ≤ x ^ (ε * n) := by
      rw [← Real.rpow_natCast x 3]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (by push_cast; linarith)
    have hxp : (x + 1) ^ 3 ≤ 8 * x ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg (x - 1), mul_pos hx0 hx0]
    have hneg : Real.exp (-c * x ^ ε) = (Real.exp (c * x ^ ε))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    set E := Real.exp (c * x ^ ε) with hEdef
    have hEpos : 0 < E := Real.exp_pos _
    have hmain : x ^ 3 * c ^ n ≤ n.factorial * E := by
      rw [hpow, div_le_iff₀ hfn] at hexp
      have : c ^ n * x ^ 3 ≤ c ^ n * x ^ (ε * n) := mul_le_mul_of_nonneg_left (by exact_mod_cast hx3) hcn.le
      nlinarith
    rw [hneg, inv_mul_le_iff₀ hEpos]
    have : (x + 1) ^ 3 ≤ (8 + K) * E := by
      have h8 : 8 * x ^ 3 ≤ K * E := by
        rw [hK, div_mul_eq_mul_div, le_div_iff₀ hcn]
        nlinarith
      nlinarith [hEpos]
    linarith [this]
