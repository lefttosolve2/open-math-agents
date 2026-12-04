import Mathlib

/-!
# Convergence of an inverted Fourier series

Source: https://mathoverflow.net/questions/482338
Credit: @bufoproover

For which irrational real numbers `x` does the series with terms
`1 / (n^3 * sin(n * π * x))` converge? The source notes that Khintchine's
theorem gives convergence for Lebesgue-almost every `x` and asks for a more
precise answer. The series includes every positive integer `n`; the odd-only
series is mentioned only as motivation from topological quantum field theory.

The criterion is that the series with terms
`(-1)^(j + p_j) * w(p_j) * q_(j+1) / q_j^3` converges. Here `p_j / q_j` is
the `j`-th regular continued-fraction convergent of `x` in lowest terms with
positive denominator, starting at `p_0 / q_0 = floor(x) / 1`. The weight
`w(p)` is `1` for even integers and `7/8` for odd integers. Mathlib gives the
convergent numerators and denominators as real numbers; taking the integer
floor of a numerator recovers its exact integer value for the parity and sign.

On each side, convergence means that the ordered partial sums have a finite
real limit, without requiring absolute convergence or equality of the two
limits. The partial sums use `1 ≤ n ≤ N` and `0 ≤ j < N`, respectively.
-/

namespace OMA.S_mo_482338

theorem main :
    ∀ x : ℝ, Irrational x →
      let cf := GenContFract.of x
      (∃ L : ℝ, Filter.Tendsto
        (fun N : ℕ => (Finset.Icc 1 N).sum fun n =>
          1 / ((n : ℝ) ^ 3 * Real.sin ((n : ℝ) * Real.pi * x)))
        Filter.atTop (nhds L)) ↔
      (∃ L : ℝ, Filter.Tendsto
        (fun N : ℕ => (Finset.range N).sum fun j =>
          let p := Int.floor (cf.nums j)
          let w : ℝ := if p % 2 = 0 then 1 else 7 / 8
          (-1 : ℝ) ^ ((j : ℤ) + p) * w * cf.dens (j + 1) / (cf.dens j) ^ 3)
        Filter.atTop (nhds L)) := by
  sorry

end OMA.S_mo_482338
