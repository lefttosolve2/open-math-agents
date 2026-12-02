import Mathlib

/-!
# For a martingale $f_0,f_1,\ldots $ how can we bound $P(\frac{1}{n} \|f_n\| \le 1$ for all $ n \ge N)$?

Source: https://mathoverflow.net/questions/332756
Credit: @marcusbuffett

Use a maximal inequality with `c = 1 / (2 * L^2)` and retain its
multiplicative constant `C` throughout.
Grouping times in successive pairs gives an explicit geometric
bound for the probability of a later crossing. It has the same
exponential rate as the pointwise union bound and a strictly
smaller prefactor when `L ≥ 2`.
-/

open MeasureTheory

namespace OMA.S_mo_332756

theorem main :
    ∀ (Ω E : Type*) [MeasurableSpace Ω] [Norm E]
      (μ : Measure Ω) (f : ℕ → Ω → E) (C c : ℝ) (N : ℕ),
    0 ≤ C → 0 < c →
    (∀ (m : ℕ), 0 < m → ∀ a : ℝ, 0 ≤ a →
      μ {ω | ∃ n ≤ m, a ≤ ‖f n ω‖} ≤ ENNReal.ofReal (C * Real.exp (-c * a ^ 2 / m))) →
    (μ {ω | ∃ n ≥ N, (n : ℝ) < ‖f n ω‖} ≤
      ENNReal.ofReal (C * (Real.exp (-c * ((N : ℝ) - 1)) / (1 - Real.exp (-2 * c))))) ∧
    (c ≤ 1 / 8 →
      Real.exp (-c * ((N : ℝ) - 1)) / (1 - Real.exp (-2 * c)) <
        Real.exp (-c * N) / (1 - Real.exp (-c))) := by
  sorry

end OMA.S_mo_332756
