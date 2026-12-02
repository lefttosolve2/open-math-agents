import OMAReductions.R_oeis_a384603_R1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic

/-!
# A ratio of a sequence to its prime count tending to `1/3`

This file proves step `H1` of the merged reduction `oeis-a384603.R1`: writing `P n` for the
number of primes up to `a n`, the integer core `H2` — eventually `(k + 1) * |3 * n - P n| < 3 * P n`
for every `k` — implies `n / P n → 1/3`.

The proof is a two-line algebraic reduction plus the Archimedean property. For `P n > 0`,

`n / P n - 1/3 = (3 * n - P n) / (3 * P n)`,

so the deviation of the ratio from `1/3` is the integer defect divided by `3 * P n`, and the
absolute value passes through the positive denominator. Dividing the integer core by `3 * P n`
and moving `k + 1` across gives `|3 * n - P n| / (3 * P n) < 1/(k+1)`. Note that `P n > 0` is
not an extra assumption: the integer core itself forces it, because its left-hand side is
nonnegative while `3 * P n` is strictly bigger. Finally, every `ε > 0` is above some
`1/(k+1)` (the reals are Archimedean), so past the threshold of the integer core for that `k`
the distance from `n / P n` to `1/3` is below `ε`, which is the epsilon definition of a limit of
a real sequence (`Metric.tendsto_atTop`). Nothing about primes enters beyond the counts.
-/

open Filter
open scoped Topology

namespace OMA.A384603Ratio

/-- The prime count up to the `n`-th term of the underlying sequence. -/
private noncomputable def pc (n : ℕ) : ℕ := Nat.primeCounting (OMA.S_oeis_a384603.a n)

/-- The deviation of `x / d` from `1/3` is the defect `3x - d` over `3d`. -/
private lemma ratio_sub_third (x d : ℝ) (hd : 0 < d) :
    x / d - 1 / 3 = (3 * x - d) / (3 * d) := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  field_simp

/-- The same identity inside an absolute value. -/
private lemma abs_ratio_sub_third (x d : ℝ) (hd : 0 < d) :
    |x / d - 1 / 3| = |3 * x - d| / (3 * d) := by
  rw [ratio_sub_third x d hd, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * d)]

/-- The bridge: the integer core gives the ratio limit. -/
private theorem ratio_tendsto
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |3 * ((n : ℕ) : ℤ) - 1 * ((pc n : ℕ) : ℤ)| < 3 * ((pc n : ℕ) : ℤ)) :
    Tendsto (fun n : ℕ => (n : ℝ) / (pc n : ℝ)) atTop (𝓝 (1 / 3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨N₀, fun n hn => ?_⟩
  -- the integer core at this `k`, with the literal `1 *` normalised away
  have hz : ((k : ℤ) + 1) * |3 * (n : ℤ) - (pc n : ℤ)| < 3 * (pc n : ℤ) := by
    simpa [pc] using hN₀ n hn
  -- the same inequality over the reals
  have hzR : ((k : ℝ) + 1) * |3 * (n : ℝ) - (pc n : ℝ)| < 3 * (pc n : ℝ) := by
    exact_mod_cast hz
  -- the core itself forces the denominator to be positive
  have hdpos : (0 : ℝ) < (pc n : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ ((k : ℝ) + 1) * |3 * (n : ℝ) - (pc n : ℝ)| := by positivity
    linarith
  -- divide by the positive `k + 1` and read the quotient as below one
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h3d : (0 : ℝ) < 3 * (pc n : ℝ) := by positivity
  have hdev : |3 * (n : ℝ) - (pc n : ℝ)| / (3 * (pc n : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hkpos, div_mul_eq_mul_div, div_lt_one h3d, mul_comm]
    exact hzR
  -- translate back into a distance and close against `1/(k+1) < ε`
  rw [Real.dist_eq, abs_ratio_sub_third _ _ hdpos]
  exact lt_trans hdev hk

end OMA.A384603Ratio

theorem OMA.solution : OMA.R_oeis_a384603_R1.H1 :=
  fun h => OMA.A384603Ratio.ratio_tendsto (by simpa [OMA.A384603Ratio.pc] using h)
