import OMAStatements.S_mo_183058

open intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_183058.main := by
  intro w c C hc hbound hw _
  have hC_pos : 0 < C := lt_of_lt_of_le hc (le_trans (hbound 0 ⟨le_rfl, zero_le_one⟩).1
    (hbound 0 ⟨le_rfl, zero_le_one⟩).2)
  have hint : ∀ m : ℕ, IntervalIntegrable (fun x : ℝ => x ^ m * w x) MeasureTheory.volume 0 1 :=
    fun m => hw.continuousOn_mul (continuous_pow m).continuousOn
  have hpow_int : ∀ m : ℕ, (∫ x in (0 : ℝ)..1, x ^ m) = 1 / ((m : ℝ) + 1) := by
    intro m
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  have hterm : ∀ k : ℕ,
      0 ≤ (OMA.S_mo_183058.moment w (2 * k) - 2 * OMA.S_mo_183058.moment w (2 * k + 1) +
            OMA.S_mo_183058.moment w (2 * k + 2)) / OMA.S_mo_183058.moment w (2 * k + 1) ∧
      (OMA.S_mo_183058.moment w (2 * k) - 2 * OMA.S_mo_183058.moment w (2 * k + 1) +
            OMA.S_mo_183058.moment w (2 * k + 2)) / OMA.S_mo_183058.moment w (2 * k + 1) ≤
          (2 * C / c) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hnum_eq :
        OMA.S_mo_183058.moment w (2 * k) - 2 * OMA.S_mo_183058.moment w (2 * k + 1) +
            OMA.S_mo_183058.moment w (2 * k + 2) =
          ∫ x in (0 : ℝ)..1, x ^ (2 * k) * (1 - x) ^ 2 * w x := by
      simp only [OMA.S_mo_183058.moment]
      rw [← integral_const_mul (2 : ℝ) (fun x : ℝ => x ^ (2 * k + 1) * w x),
        ← integral_sub (hint (2 * k)) ((hint (2 * k + 1)).const_mul 2),
        ← integral_add ((hint (2 * k)).sub ((hint (2 * k + 1)).const_mul 2)) (hint (2 * k + 2))]
      refine integral_congr fun x _ => ?_
      ring
    have hnum_nonneg :
        0 ≤ OMA.S_mo_183058.moment w (2 * k) - 2 * OMA.S_mo_183058.moment w (2 * k + 1) +
            OMA.S_mo_183058.moment w (2 * k + 2) := by
      rw [hnum_eq]
      refine integral_nonneg zero_le_one fun x hx => ?_
      have hw0 : 0 ≤ w x := le_trans hc.le (hbound x hx).1
      exact mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _)) hw0
    have hnum_le :
        OMA.S_mo_183058.moment w (2 * k) - 2 * OMA.S_mo_183058.moment w (2 * k + 1) +
            OMA.S_mo_183058.moment w (2 * k + 2) ≤
          C * (2 / (((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)))) := by
      rw [hnum_eq]
      have hle_int :
          (∫ x in (0 : ℝ)..1, x ^ (2 * k) * (1 - x) ^ 2 * w x) ≤
            ∫ x in (0 : ℝ)..1, C * (x ^ (2 * k) - 2 * x ^ (2 * k + 1) + x ^ (2 * k + 2)) := by
        refine integral_mono_on zero_le_one
          (hw.continuousOn_mul
            ((continuous_pow (2 * k)).mul ((continuous_const.sub continuous_id).pow 2)).continuousOn)
          ((((continuous_pow (2 * k)).sub (continuous_const.mul (continuous_pow (2 * k + 1)))).add
            (continuous_pow (2 * k + 2))).const_mul C |>.intervalIntegrable 0 1)
          fun x hx => ?_
        have hfac : x ^ (2 * k) * (1 - x) ^ 2 = x ^ (2 * k) - 2 * x ^ (2 * k + 1) + x ^ (2 * k + 2) := by
          ring
        rw [← hfac, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hbound x hx).2
          (mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _))
      refine hle_int.trans_eq ?_
      rw [integral_const_mul,
        integral_add ((continuous_pow (2 * k)).intervalIntegrable 0 1 |>.sub
          ((continuous_pow (2 * k + 1)).intervalIntegrable 0 1 |>.const_mul 2))
          ((continuous_pow (2 * k + 2)).intervalIntegrable 0 1),
        integral_sub ((continuous_pow (2 * k)).intervalIntegrable 0 1)
          ((continuous_pow (2 * k + 1)).intervalIntegrable 0 1 |>.const_mul 2),
        integral_const_mul, hpow_int (2 * k), hpow_int (2 * k + 1), hpow_int (2 * k + 2)]
      push_cast
      have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      congr 1
      field_simp
      ring
    have hden_ge :
        c / (2 * (k : ℝ) + 2) ≤ OMA.S_mo_183058.moment w (2 * k + 1) := by
      have hden_int :
          (∫ x in (0 : ℝ)..1, c * x ^ (2 * k + 1)) ≤ OMA.S_mo_183058.moment w (2 * k + 1) := by
        refine integral_mono_on zero_le_one
          (((continuous_pow (2 * k + 1)).const_mul c).intervalIntegrable 0 1)
          (hint (2 * k + 1))
          fun x hx => ?_
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left (hbound x hx).1 (pow_nonneg hx.1 _)
      refine le_trans ?_ hden_int
      rw [integral_const_mul, hpow_int (2 * k + 1)]
      push_cast
      exact le_of_eq (by ring)
    have hden_pos : 0 < OMA.S_mo_183058.moment w (2 * k + 1) :=
      lt_of_lt_of_le (by positivity) hden_ge
    refine ⟨div_nonneg hnum_nonneg hden_pos.le, ?_⟩
    have hdiv :
        (OMA.S_mo_183058.moment w (2 * k) - 2 * OMA.S_mo_183058.moment w (2 * k + 1) +
            OMA.S_mo_183058.moment w (2 * k + 2)) / OMA.S_mo_183058.moment w (2 * k + 1) ≤
          (C * (2 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)))) /
            (c / (2 * (k : ℝ) + 2)) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    refine hdiv.trans ?_
    have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have hsimp :
        (C * (2 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)))) /
            (c / (2 * (k : ℝ) + 2)) =
          (2 * C / c) * (1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))) := by
      field_simp
    rw [hsimp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have hsum_base : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  exact Summable.of_nonneg_of_le (fun k => (hterm k).1) (fun k => (hterm k).2)
    (hsum_base.mul_left (2 * C / c))
