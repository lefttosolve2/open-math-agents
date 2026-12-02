import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2
import Mathlib

/-!
Step Erdos126.erdos_126.variants.isLittleO.R2.H1: the integer power bounds on `n ^ (m * f n)`
imply `f n = o(n / log n)`.

Fix `c > 0` and choose `m` with `1/(m+1) < c`. The integer core gives `N` such that
`n ^ ((m+1) * f n) ≤ 2 ^ n` for all `n ≥ N`. For `n ≥ max N 2` both sides are positive, so taking
logarithms and using `Real.log_pow` yields

  `(m+1) * f n * log n ≤ n * log 2 ≤ n`,

because `log 2 ≤ 1` (from `2 ≤ exp 1`). Dividing by `(m+1) * log n > 0` gives

  `f n ≤ (n / (m+1)) / log n = (1/(m+1)) * (n / log n) ≤ c * (n / log n)`,

and `n / log n ≥ 0`, which is exactly the `isLittleO_iff` condition.
-/

open OMA.R_Erdos126_erdos_126_variants_isLittleO_R2
open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R2.H1 := by
  intro h f hf
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- pick a positive integer `m` with `1/m < c`
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
  set m : ℕ := k + 1 with hm_def
  have hm0 : 0 < m := Nat.succ_pos k
  have hmc : 1 / (m : ℝ) < c := by
    simpa [m] using hk
  have hm0R : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  obtain ⟨N, hN⟩ := h f hf m hm0
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  -- the integer power bound, cast to `ℝ`
  have hcast : (n : ℝ) ^ (m * f n) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hN n hnN
  -- positivity of both sides
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- take logarithms
  have hlog_le : Real.log ((n : ℝ) ^ (m * f n)) ≤ Real.log ((2 : ℝ) ^ n) :=
    Real.log_le_log (by positivity) hcast
  rw [Real.log_pow, Real.log_pow] at hlog_le
  push_cast at hlog_le
  -- `log 2 ≤ 1`
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_two_lt_d9]
  have hbound : (m : ℝ) * (f n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := hnpos.le
    have h2' : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 hnn
    nlinarith [hlog_le, h2']
  -- divide by `m * log n`
  have hfn_mul : (f n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm0R]
    nlinarith [hbound]
  have hfn : (f n : ℝ) ≤ ((n : ℝ) / Real.log (n : ℝ)) / (m : ℝ) := by
    calc (f n : ℝ) = ((f n : ℝ) * Real.log (n : ℝ)) / Real.log (n : ℝ) := by
          field_simp
      _ ≤ ((n : ℝ) / (m : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hfn_mul hlogpos.le
      _ = ((n : ℝ) / Real.log (n : ℝ)) / (m : ℝ) := by ring
  -- replace `1/m` by `c`, using `n / log n ≥ 0`
  have hq : (0 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) :=
    div_nonneg hnpos.le hlogpos.le
  have hfin : ((n : ℝ) / Real.log (n : ℝ)) / (m : ℝ)
      ≤ c * ((n : ℝ) / Real.log (n : ℝ)) := by
    have heq : ((n : ℝ) / Real.log (n : ℝ)) / (m : ℝ)
        = (1 / (m : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hmc.le hq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (f n)),
    abs_of_nonneg hq]
  linarith [hfn, hfin]
