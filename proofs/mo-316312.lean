import OMAStatements.S_mo_316312
import Mathlib

/-!
# Chernoff-style bound for a truncated weighted binomial sum

We prove that for `w > 1`, `0 < α < 1`, and `t = min 1 (α / (w * (1 - α)))`,
the truncated weighted binomial sum up to `α * n` is bounded by `(1 + w * t) ^ n / t ^ (α * n)`.
The proof multiplies by `t ^ (α * n)`, bounds `t ^ (α * n) ≤ t ^ i` for `i ≤ α * n`
since `0 < t ≤ 1`, and extends the non-negative sum to all of `Finset.range (n + 1)`
using the binomial theorem (`add_pow`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_316312.main := by
  intro n α w hw hα0 hα1
  dsimp only
  set t : ℝ := min 1 (α / (w * (1 - α)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hα0 (mul_pos (by linarith) (by linarith)))
  have ht_le : t ≤ 1 := min_le_left _ _
  have hpow_pos : 0 < t ^ (α * (n : ℝ)) := Real.rpow_pos_of_pos ht_pos _
  rw [le_div_iff₀ hpow_pos, Finset.sum_mul]
  have h1 :
      ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * (n : ℝ)),
        (n.choose i : ℝ) * w ^ i * t ^ (α * (n : ℝ)) ≤
      ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * (n : ℝ)),
        (n.choose i : ℝ) * (w * t) ^ i := by
    apply Finset.sum_le_sum
    intro i hi
    have hi_le : (i : ℝ) ≤ α * (n : ℝ) := (Finset.mem_filter.mp hi).2
    have ht_pow : t ^ (α * (n : ℝ)) ≤ t ^ i := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le hi_le
    have hcoeff : 0 ≤ (n.choose i : ℝ) * w ^ i := by positivity
    calc
      (n.choose i : ℝ) * w ^ i * t ^ (α * (n : ℝ))
          ≤ (n.choose i : ℝ) * w ^ i * t ^ i := mul_le_mul_of_nonneg_left ht_pow hcoeff
      _ = (n.choose i : ℝ) * (w * t) ^ i := by rw [mul_pow, mul_assoc]
  have h2 :
      ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * (n : ℝ)),
        (n.choose i : ℝ) * (w * t) ^ i ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (w * t) ^ i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro i _ _
    positivity
  have h3 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (w * t) ^ i = (1 + w * t) ^ n := by
    rw [add_comm (1 : ℝ) (w * t), add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith
