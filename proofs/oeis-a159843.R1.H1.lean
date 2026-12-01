import OMAReductions.R_oeis_a159843_R1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic

/-!
# From integer error bounds to density `1/2` (A159843)

This file proves step `H1` of the merged reduction `oeis-a159843.R1`, the bridge from the
integer core `H2` to the statement that the counting function `C N` of the sums of two
rational cubes has density `1/2`, i.e. `C N / N → 1/2`.

Fix `N > 0` and write `C N` for the count. The integer core prescribes, for every `k`, that
eventually

`(k + 1) * | 2 * C N - N | < 2 * N`.

Two elementary rewrites turn that into a statement about the ratio `C N / N`. First the
deviation from `1/2` is exactly the integer defect divided by `2N`,

`C N / N - 1/2 = (2 * C N - N) / (2 * N)`,

and `2N > 0`, so the absolute value passes through the division. Second, dividing the integer
core by the positive `2N` and carrying `k + 1` to the other side gives

`| 2 * C N - N | / (2 * N) < 1 / (k + 1)`.

Hence for each `k` the deviation is eventually below `1/(k+1)`. Since the reals are
Archimedean, any `ε > 0` is above some `1/(k+1)` (take `k+1` the ceiling of `1/ε`), and
choosing the threshold of the integer core for that `k` (and `N >= 1`) shows that the
deviation is eventually below `ε`. That is precisely the epsilon definition of
`C N / N → 1/2` for a sequence of reals, `Metric.tendsto_atTop`.
-/

open Filter
open scoped Topology

namespace OMA.A159843Density

/-- The deviation of `x / N` from `1/2` is the defect `2x - N` divided by `2N`. -/
private lemma ratio_sub_half (x N : ℝ) (hN : 0 < N) :
    x / N - 1 / 2 = (2 * x - N) / (2 * N) := by
  have hN0 : N ≠ 0 := ne_of_gt hN
  field_simp

/-- The same identity inside an absolute value. -/
private lemma abs_ratio_sub_half (x N : ℝ) (hN : 0 < N) :
    |x / N - 1 / 2| = |2 * x - N| / (2 * N) := by
  rw [ratio_sub_half x N hN, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]

/-- The bridge: the integer core implies the density limit. -/
private theorem density_of_integer_bounds
    (h : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * (((OMA.S_oeis_a159843.countSumTwoRatCubes N) : ℕ) : ℤ)
        - (N : ℤ)| < 2 * (N : ℤ)) :
    Tendsto (fun N : ℕ => (OMA.S_oeis_a159843.countSumTwoRatCubes N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn1
    exact_mod_cast this
  -- the integer core at this `k`, with the literal `1 * n` normalised away
  have hz : ((k : ℤ) + 1) *
      |2 * (((OMA.S_oeis_a159843.countSumTwoRatCubes n) : ℕ) : ℤ) - (n : ℤ)|
        < 2 * (n : ℤ) := by
    simpa using hN₀ n (le_trans (le_max_left N₀ 1) hn)
  -- and the same inequality over the reals
  have hzR : ((k : ℝ) + 1) *
      |2 * (OMA.S_oeis_a159843.countSumTwoRatCubes n : ℝ) - (n : ℝ)| < 2 * (n : ℝ) := by
    exact_mod_cast hz
  -- divide by the positive `k + 1` and read the quotient as smaller than one
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hdev : |2 * (OMA.S_oeis_a159843.countSumTwoRatCubes n : ℝ) - (n : ℝ)|
      / (2 * (n : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hkpos, div_mul_eq_mul_div, div_lt_one h2n, mul_comm]
    exact hzR
  -- translate back into a distance and close against `1/(k+1) < ε`
  rw [Real.dist_eq, abs_ratio_sub_half _ _ hnpos]
  exact lt_trans hdev hk

end OMA.A159843Density

theorem OMA.solution : OMA.R_oeis_a159843_R1.H1 :=
  fun h => OMA.A159843Density.density_of_integer_bounds (by simpa using h)
