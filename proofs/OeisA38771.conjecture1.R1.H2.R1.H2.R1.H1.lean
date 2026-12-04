import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1

open Filter Finset

theorem OMA.solution : OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1.H1
  intro h ε hε
  obtain ⟨N₀, hN⟩ := h (⌈1 / ε⌉₊ + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨q, r, hprop, hle⟩ := hN n hn
  refine ⟨q, r, hprop, ?_⟩
  have hle' : ((⌈1 / ε⌉₊ : ℝ) + 1) * ((q : ℝ) * (r : ℝ)) ≤
      (2 * ((⌈1 / ε⌉₊ : ℝ) + 1) + 1) * ((Nat.nth Nat.Prime n : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hle
  have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hinv : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
  have hc1 : ε * (1 / ε) ≤ ε * (⌈1 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hceil hε.le
  have hm1 : 1 ≤ ε * ((⌈1 / ε⌉₊ : ℝ) + 1) := by nlinarith
  have hmpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℝ) + 1 := by positivity
  have hP2 : (0 : ℝ) ≤ ((Nat.nth Nat.Prime n : ℕ) : ℝ) ^ 2 := by positivity
  have hk := mul_le_mul_of_nonneg_right hm1 hP2
  have key : ((⌈1 / ε⌉₊ : ℝ) + 1) * ((q : ℝ) * (r : ℝ)) ≤
      ((⌈1 / ε⌉₊ : ℝ) + 1) * ((2 + ε) * ((Nat.nth Nat.Prime n : ℕ) : ℝ) ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left key hmpos
