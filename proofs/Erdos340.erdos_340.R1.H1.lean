import OMAReductions.R_Erdos340_erdos_340_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos340_erdos_340_R1.H1 := by
  intro hcore ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < 2 * ε)
  obtain ⟨C, N₀, hC, hb⟩ := hcore j
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by linarith
  set c := (Set.range Finset.greedySidon ∩ Set.Icc 1 n).ncard
  have hR : (n : ℝ) ^ j ≤ C * (c : ℝ) ^ (2 * j + 2) := by
    exact_mod_cast hb n (le_of_max_le_left hn)
  have hk : (2 * j + 2 : ℕ) ≠ 0 := by omega
  -- root of the core bound
  have hroot : (n : ℝ) ^ ((j : ℝ) * ((2 * j + 2 : ℕ) : ℝ)⁻¹) ≤ C * c := by
    rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
    have h1 : ((n : ℝ) ^ j) ^ (((2 * j + 2 : ℕ) : ℝ)⁻¹) ≤
        ((C : ℝ) * (c : ℝ) ^ (2 * j + 2)) ^ (((2 * j + 2 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hR (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg c) hk] at h1
    have h2 : (C : ℝ) ^ (((2 * j + 2 : ℕ) : ℝ)⁻¹) ≤ C := by
      calc (C : ℝ) ^ (((2 * j + 2 : ℕ) : ℝ)⁻¹) ≤ (C : ℝ) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le hC1
            have : (1 : ℝ) ≤ ((2 * j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * j + 2)
            exact inv_le_one_of_one_le₀ this
        _ = C := Real.rpow_one _
    calc ((n : ℝ) ^ j) ^ (((2 * j + 2 : ℕ) : ℝ)⁻¹)
        ≤ (C : ℝ) ^ (((2 * j + 2 : ℕ) : ℝ)⁻¹) * c := h1
      _ ≤ C * c := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg c)
  have hexp : 1 / 2 - ε ≤ (j : ℝ) * ((2 * j + 2 : ℕ) : ℝ)⁻¹ := by
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have e : (j : ℝ) * ((2 * j + 2 : ℕ) : ℝ)⁻¹ = 1 / 2 - 1 / (2 * ((j : ℝ) + 1)) := by
      push_cast
      field_simp
      ring
    rw [e]
    have : 1 / (2 * ((j : ℝ) + 1)) = (1 / ((j : ℝ) + 1)) / 2 := by
      field_simp
    rw [this]
    linarith
  have hlhs : √(n : ℝ) / (n : ℝ) ^ ε = (n : ℝ) ^ (1 / 2 - ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hlhs]
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 hexp) hroot
