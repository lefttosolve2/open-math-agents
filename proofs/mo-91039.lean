import OMAStatements.S_mo_91039
import Mathlib

/-!
# The entropy bound on the volume of a Hamming ball

Put `p = t / n ≤ 1/2` and `Q = p^t (1 - p)^(n - t)`. The right-hand side is `1 / Q`. For `i ≤ t`,
`Q ≤ p^i (1 - p)^(n - i)` because `p ≤ 1 - p`, so
`(∑ i ≤ t, C(n, i)) Q ≤ ∑ i ≤ n, C(n, i) p^i (1 - p)^(n - i) = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_91039.main := by
  intro n t hnt
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · subst ht0
    simp
  · have hn : 0 < n := by omega
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (t : ℝ) / n := ⟨_, rfl⟩
    rw [← hp]
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have htr : (0 : ℝ) < t := by exact_mod_cast htpos
    have hp0 : 0 < p := by
      rw [hp]
      positivity
    have hp2 : p ≤ 1 / 2 := by
      rw [hp, div_le_iff₀ hnr]
      have h2 : (2 : ℝ) * t ≤ n := by exact_mod_cast hnt
      linarith
    have hq0 : 0 < 1 - p := by linarith
    have hpq : p ≤ 1 - p := by linarith
    have hnp : (n : ℝ) * p = t := by
      rw [hp]
      field_simp
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = p ^ t * (1 - p) ^ (n - t) := ⟨_, rfl⟩
    have hQpos : 0 < Q := by
      rw [hQ]
      exact mul_pos (pow_pos hp0 _) (pow_pos hq0 _)
    have hlogQ : Real.log Q = t * Real.log p + ((n - t : ℕ) : ℝ) * Real.log (1 - p) := by
      rw [hQ, Real.log_mul (pow_pos hp0 _).ne' (pow_pos hq0 _).ne', Real.log_pow, Real.log_pow]
    have hcast : ((n - t : ℕ) : ℝ) = (n : ℝ) - t := by
      rw [Nat.cast_sub (by omega)]
    have hrhs : (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy p / Real.log 2)) = Q⁻¹ := by
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have e0 : Real.log 2 * ((n : ℝ) * (Real.binEntropy p / Real.log 2)) =
          (n : ℝ) * Real.binEntropy p := by
        field_simp
      have e : (n : ℝ) * Real.binEntropy p = -Real.log Q := by
        unfold Real.binEntropy
        rw [hlogQ, hcast, Real.log_inv, Real.log_inv, ← hnp]
        ring
      rw [e0, e, Real.exp_neg, Real.exp_log hQpos]
    rw [hrhs, ← one_div, le_div_iff₀ hQpos]
    have hfull : ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) = 1 := by
      rw [← add_pow]
      simp
    calc (∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)) * Q
        = ∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ) * Q := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ Finset.range (t + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : p ^ (t - i) ≤ (1 - p) ^ (t - i) := pow_le_pow_left₀ hp0.le hpq _
          have e1 : p ^ t = p ^ i * p ^ (t - i) := by
            rw [← pow_add]
            congr 1
            omega
          have e2 : (1 - p) ^ (n - i) = (1 - p) ^ (n - t) * (1 - p) ^ (t - i) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hQ, e1, e2]
          have hc : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
          have ha : 0 ≤ p ^ i := pow_nonneg hp0.le _
          have hb : 0 ≤ (1 - p) ^ (n - t) := pow_nonneg hq0.le _
          have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hb)
          have h2 : p ^ i * p ^ (t - i) * (1 - p) ^ (n - t) ≤
              p ^ i * ((1 - p) ^ (n - t) * (1 - p) ^ (t - i)) := by
            nlinarith [h3]
          calc (n.choose i : ℝ) * (p ^ i * p ^ (t - i) * (1 - p) ^ (n - t))
              = (p ^ i * p ^ (t - i) * (1 - p) ^ (n - t)) * (n.choose i : ℝ) := mul_comm _ _
            _ ≤ p ^ i * ((1 - p) ^ (n - t) * (1 - p) ^ (t - i)) * (n.choose i : ℝ) :=
                mul_le_mul_of_nonneg_right h2 hc
      _ ≤ ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_subset_range.mpr (by omega)
          · intro i _ _
            exact mul_nonneg (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq0.le _))
              (Nat.cast_nonneg _)
      _ = 1 := hfull
