import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1

open Filter Finset

theorem OMA.solution : OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1.H1 := by
  intro h ε hε
  set m : ℕ := max 1 (Nat.ceil (1 / ε))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv : 1 / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_le_iff₀ hε).mp hceil
    linarith
  obtain ⟨N₀, hN₀⟩ := h m hm1
  refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
  obtain ⟨q, r, hcond, hbound⟩ := hN₀ n hn
  refine ⟨q, r, hcond, ?_⟩
  have hnat : ((m * (q * r) : ℕ) : ℝ) ≤ (((2 * m + 1) * (Nat.nth Nat.Prime n) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hbound
  push_cast at hnat
  have hdiv : (q : ℝ) * (r : ℝ) ≤ (2 + 1 / (m : ℝ)) * (Nat.nth Nat.Prime n : ℝ) ^ 2 := by
    have hmul : (m : ℝ) * ((q : ℝ) * (r : ℝ)) ≤
        (m : ℝ) * ((2 + 1 / (m : ℝ)) * (Nat.nth Nat.Prime n : ℝ) ^ 2) := by
      have hrhs : (m : ℝ) * ((2 + 1 / (m : ℝ)) * (Nat.nth Nat.Prime n : ℝ) ^ 2) =
          (2 * (m : ℝ) + 1) * (Nat.nth Nat.Prime n : ℝ) ^ 2 := by
        field_simp
      linarith
    exact le_of_mul_le_mul_left hmul hm_pos
  have hstep : (2 + 1 / (m : ℝ)) * (Nat.nth Nat.Prime n : ℝ) ^ 2 ≤
      (2 + ε) * (Nat.nth Nat.Prime n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact le_trans hdiv hstep
