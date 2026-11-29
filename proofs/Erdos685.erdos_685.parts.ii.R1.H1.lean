import OMAReductions.R_Erdos685_erdos_685_parts_ii_R1

-- Credit: @Oceanswave
/-! Natural-exponent lifting, `ε ≥ 1` vacuity, and `rpow`-elimination bridge
(`Erdos685.erdos_685.parts.ii.R1.H1`). -/

open Filter
open scoped ArithmeticFunction.omega Classical

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_ii_R1.H1 := by
  rintro ⟨m, hm, hmain⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨(m : ℝ), hm_pos, ?_⟩
  intro ε hε δ hδ
  by_cases hε1 : 1 ≤ ε
  · filter_upwards [eventually_ge_atTop 4] with n hn4 k hk_lo hk_hi
    have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hlog_gt1 : 1 < Real.log (n : ℝ) := by
      have he_lt : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
      have := Real.log_lt_log (Real.exp_pos 1) he_lt
      rwa [Real.log_exp] at this
    have hpow_gt1 : 1 < Real.log (n : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast]
      exact one_lt_pow₀ hlog_gt1 (by omega)
    have hrpow_le1 : (n : ℝ) ^ (1 - ε) ≤ 1 := by
      have h1 : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      simpa using h1
    linarith
  · push Not at hε1
    set a : ℕ := max 2 ⌈1 / ε⌉₊
    set b : ℕ := max 1 ⌈1 / δ⌉₊
    have ha2 : 2 ≤ a := le_max_left _ _
    have hb1 : 1 ≤ b := le_max_left _ _
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have ha_inv : 1 / (a : ℝ) ≤ ε := by
      have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈1 / ε⌉₊ : ℝ) ≤ (a : ℝ) := by exact_mod_cast le_max_right 2 _
      have h3 : 1 / ε ≤ (a : ℝ) := h1.trans h2'
      rw [div_le_iff₀ hε] at h3
      rw [div_le_iff₀ ha_pos]
      linarith
    have hb_inv : 1 / (b : ℝ) ≤ δ := by
      have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈1 / δ⌉₊ : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_max_right 1 _
      have h3 : 1 / δ ≤ (b : ℝ) := h1.trans h2'
      rw [div_le_iff₀ hδ] at h3
      rw [div_le_iff₀ hb_pos]
      linarith
    obtain ⟨N, hN⟩ := hmain a b ha2 hb1
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn k hk_lo hk_hi
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hk_lo' : (Real.log (n : ℝ)) ^ m ≤ (k : ℝ) := by
      rwa [Real.rpow_natCast] at hk_lo
    have hk_le_a : (k : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (a : ℝ)) := by
      have h1 : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - 1 / (a : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      exact hk_hi.trans h1
    have hka_r : ((k : ℝ) ^ a) ≤ ((n : ℝ) ^ (a - 1)) := by
      have h1 : ((k : ℝ) ^ a) ≤ (((n : ℝ) ^ (1 - 1 / (a : ℝ))) ^ a) :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_a a
      have hrhs : (((n : ℝ) ^ (1 - 1 / (a : ℝ))) ^ a) = (n : ℝ) ^ (a - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        have hexp : (1 - 1 / (a : ℝ)) * (a : ℝ) = ((a - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ a)]
          push_cast
          field_simp
        rw [hexp, Real.rpow_natCast]
      rwa [hrhs] at h1
    have hka : k ^ a ≤ n ^ (a - 1) := by exact_mod_cast hka_r
    have hstep := hN n hnN k hk_lo' hka
    have hsum_nn : 0 ≤ (k : ℝ) * Erdos685.primeRecipSum k n := by
      refine mul_nonneg (Nat.cast_nonneg k) ?_
      unfold Erdos685.primeRecipSum
      exact Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)
    have hω : (ω (n.choose k) : ℝ) = ((n.choose k).primeFactors.card : ℝ) := by
      rw [ArithmeticFunction.cardDistinctFactors_apply]
      rfl
    rw [hω]
    exact hstep.trans (mul_le_mul_of_nonneg_right hb_inv hsum_nn)
