import OMAReductions.R_Erdos864_erdos_864_R1
import Mathlib

open Filter
open scoped Finset

theorem OMA.solution : OMA.R_Erdos864_erdos_864_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hmpos
    omega
  have hεm : 1 ≤ ε * m := by
    have := (div_lt_iff₀ hε).mp hm
    nlinarith
  obtain ⟨N₀, hN₀⟩ := h m hm1
  filter_upwards [eventually_ge_atTop N₀] with N hN A hA hrep
  have hs : ∃ s : ℕ, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s := by
    have key : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) →
        1 < #(Erdos864.sumRepresentations A (a + b)) := by
      intro a ha b hb c hc d hd hab hcd hsum hne
      rw [Finset.one_lt_card]
      refine ⟨(a, b), ?_, (c, d), ?_, hne⟩
      · simp [Erdos864.sumRepresentations, ha, hb, hab]
      · simp [Erdos864.sumRepresentations, hc, hd, hcd, hsum]
    by_cases hex : ∃ n, 1 < #(Erdos864.sumRepresentations A n)
    · obtain ⟨n, hn⟩ := hex
      exact ⟨n, fun a ha b hb c hc d hd hab hcd hsum hne =>
        hrep _ _ (key a ha b hb c hc d hd hab hcd hsum hne) hn⟩
    · exact ⟨0, fun a ha b hb c hc d hd hab hcd hsum hne =>
        absurd ⟨_, key a ha b hb c hc d hd hab hcd hsum hne⟩ hex⟩
  have hb := hN₀ N hN A hA hs
  have hbR : 3 * (m : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 * N := by
    exact_mod_cast hb
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hRHS : 0 ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hRHS two_ne_zero]
  have e : ((1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)) ^ 2
      = (1 + ε) ^ 2 * (4 / 3) * N := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
  rw [e]
  have h1 : (m : ℝ) + 1 ≤ (1 + ε) * m := by linarith
  have h2 : ((m : ℝ) + 1) ^ 2 ≤ ((1 + ε) * m) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : 3 * (m : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤ 3 * (m : ℝ) ^ 2 * ((1 + ε) ^ 2 * (4 / 3) * N) := by
    calc 3 * (m : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 * N := hbR
      _ ≤ 4 * ((1 + ε) * m) ^ 2 * N := by gcongr
      _ = 3 * (m : ℝ) ^ 2 * ((1 + ε) ^ 2 * (4 / 3) * N) := by ring
  exact le_of_mul_le_mul_left h4 (by positivity)
