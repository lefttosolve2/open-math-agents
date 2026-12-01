import OMAReductions.R_oeis_a375575_R1
import Mathlib

/-!
Step `oeis-a375575.R1.H1`: the integer digit-count bounds give `#{a = d}/#{a ≠ -1} → 1/10`.

For a fixed digit `d < 10` the integer core says that for every `k` and all large `N`,
`(k+1) |10 · #{n < N : a n = d} - #{n < N : a n ≠ -1}| < 10 · #{n < N : a n ≠ -1}`.
The right-hand side dominates a nonnegative left-hand side, so the denominator
`D(N) = #{n < N : a n ≠ -1}` is positive, and dividing by `10 D(N)` gives

  `|N_d(N)/D(N) - 1/10| = |10 N_d(N) - D(N)| / (10 D(N)) < 1/(k+1)`.

Given `ε > 0` choose `k` with `1/(k+1) < ε` (any `k > 1/ε` works since then `1 < ε (k+1)`),
and the core's threshold makes the distance to `1/10` smaller than `ε`.
-/

open OMA.S_oeis_a375575

theorem OMA.solution : OMA.R_oeis_a375575_R1.H1 := by
  intro hcore d hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hkpos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := lt_trans (inv_pos.mpr hε) hk
    exact_mod_cast this
  have hsmall : 1 / ((k : ℝ) + 1) < ε := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hk1]
    have h1 : (1 : ℝ) < ε * (k : ℝ) := by
      have := mul_lt_mul_of_pos_left hk hε
      rwa [mul_inv_cancel₀ hε.ne'] at this
    nlinarith
  obtain ⟨N₀, hN⟩ := hcore d hd k
  refine ⟨N₀, fun N hNge => ?_⟩
  have hineq := hN N hNge
  -- the denominator is positive, as it dominates a nonnegative left-hand side
  have habs0 : (0 : ℤ) ≤
      |10 * (((((Finset.range N).filter (fun n => a n = (d : ℤ))).card) : ℕ) : ℤ) -
        1 * (((((Finset.range N).filter (fun n => a n ≠ -1)).card) : ℕ) : ℤ)| := abs_nonneg _
  have hkz : (0 : ℤ) < (k : ℤ) + 1 := by
    have : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    linarith
  have hDpos : (0 : ℤ) < 10 * (((((Finset.range N).filter (fun n => a n ≠ -1)).card) : ℕ) : ℤ) :=
    lt_of_le_of_lt (mul_nonneg hkz.le habs0) hineq
  have hD : (0 : ℝ) < 10 * ((((Finset.range N).filter (fun n => a n ≠ -1)).card : ℕ) : ℝ) := by
    exact_mod_cast hDpos
  -- the integer bound, cast to the reals
  have hR : ((k : ℝ) + 1) *
        |10 * (((((Finset.range N).filter (fun n => a n = (d : ℤ))).card) : ℕ) : ℝ) -
          1 * (((((Finset.range N).filter (fun n => a n ≠ -1)).card) : ℕ) : ℝ)|
      < 10 * (((((Finset.range N).filter (fun n => a n ≠ -1)).card) : ℕ) : ℝ) := by
    exact_mod_cast hineq
  have hk1R : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have hdiff : (((Finset.range N).filter (fun n => a n = (d : ℤ))).card : ℝ)
        / ((((Finset.range N).filter (fun n => a n ≠ -1)).card : ℝ)) - 1 / 10
      = (10 * (((((Finset.range N).filter (fun n => a n = (d : ℤ))).card) : ℕ) : ℝ) -
          1 * (((((Finset.range N).filter (fun n => a n ≠ -1)).card) : ℕ) : ℝ))
        / (10 * (((((Finset.range N).filter (fun n => a n ≠ -1)).card) : ℕ) : ℝ)) := by
    have hD0 : ((((Finset.range N).filter (fun n => a n ≠ -1)).card : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < ((((Finset.range N).filter (fun n => a n ≠ -1)).card : ℕ) : ℝ) := by
        nlinarith [hD]
      exact ne_of_gt this
    field_simp
  rw [hdiff, abs_div, abs_of_pos hD]
  have h2 : |10 * (((((Finset.range N).filter (fun n => a n = (d : ℤ))).card) : ℕ) : ℝ) -
        1 * (((((Finset.range N).filter (fun n => a n ≠ -1)).card) : ℕ) : ℝ)|
        / (10 * (((((Finset.range N).filter (fun n => a n ≠ -1)).card) : ℕ) : ℝ))
      < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hD hk1R]
    nlinarith [hR]
  linarith
