import Mathlib

/-!
# Largest deviations for uniform order statistics

Source: https://mathoverflow.net/questions/302955 (Gericault, 16 June 2018).

Let `X_1, ..., X_n` be i.i.d. random variables, uniform on `[0, 1]`, with order statistics
`X^(1) ≤ X^(2) ≤ ... ≤ X^(n)`, and write `Δ^(i) = |X^(i) - E X^(i)|`. The question asks to
show that `sup_{1 ≤ i ≤ n} Δ^(i)` tends to `0` in probability as `n → ∞`.

For every `n` the variables `X n 0, ..., X n (n - 1)` live on their own probability space
`(Ω n, P n)`; they are measurable, mutually independent, and each has law the Lebesgue
measure restricted to `[0, 1]` (the uniform law on `[0, 1]`). The order statistics are read off
`Tuple.sort`: `orderStat x i` is the entry of index `i` (counted from `0`) of the tuple `x`
sorted in increasing order. Convergence in probability to `0` means that for every `ε > 0` the
probability of the event `ε ≤ sup_i Δ^(i)` tends to `0`.
-/

namespace OMA.S_mo_302955

open MeasureTheory ProbabilityTheory Filter Topology

/-- The order statistic of index `i` (counted from `0`) of a tuple `x` of reals: the entry of
index `i` once `x` is sorted in increasing order. -/
noncomputable def orderStat {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x (Tuple.sort x i)

/-- The largest deviation of the uniform order statistics from their means tends to `0` in
probability. -/
theorem main :
    ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
      (X : ∀ n, Fin n → Ω n → ℝ),
      (∀ n, IsProbabilityMeasure (P n)) →
      (∀ n j, Measurable (X n j)) →
      (∀ n, iIndepFun (X n) (P n)) →
      (∀ n j, (P n).map (X n j) = volume.restrict (Set.Icc (0 : ℝ) 1)) →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => P n {ω | ε ≤ ⨆ i : Fin n,
            |orderStat (fun j => X n j ω) i -
              ∫ ω', orderStat (fun j => X n j ω') i ∂(P n)|})
          atTop (𝓝 0) := by
  sorry

end OMA.S_mo_302955
