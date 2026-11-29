import Mathlib

/-!
# Sum of the terms of a cubic recurrence approaching `1`

Source: https://mathoverflow.net/questions/134017

Question (MathOverflow 134017, 2013). For an integer `N` and any `ε ∈ (0, 1)`, define a sequence
by `u₀ = N` and, for all `k ≥ 1`,
`u_k = u_{k-1} - ε²/(2N) · u_{k-1}(u_{k-1} - 1) + ε³/(6N²) · u_{k-1}(u_{k-1} - 1)(u_{k-1} - 2)`.
The claim is that `∑_{k ≥ 0} (u_k - 1) ≤ C · N log N` for some `0 < C < ∞` independent of `N`.

Conventions:
* `N` ranges over the positive integers (the sequence starts at `u₀ = N`).
* For each fixed `ε ∈ (0, 1)` the constant `C` may depend on `ε` but not on `N`.
* `main` states that the series `∑_{k ≥ 0} (u_k - 1)` converges and that its sum is at most
  `C · N · log N`.
-/

namespace OMA.S_mo_134017

/-- For every `ε ∈ (0, 1)` there is a constant `C > 0` such that, for every positive integer `N`,
the series `∑ (u_k - 1)` of the recurrence started at `u₀ = N` converges with sum at most
`C · N · log N`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ N : ℕ, 1 ≤ N → ∀ u : ℕ → ℝ, u 0 = N →
          (∀ k, u (k + 1) = u k - ε ^ 2 / (2 * N) * u k * (u k - 1)
              + ε ^ 3 / (6 * N ^ 2) * u k * (u k - 1) * (u k - 2)) →
            Summable (fun k => u k - 1) ∧
              ∑' k, (u k - 1) ≤ C * N * Real.log N := by
  sorry

end OMA.S_mo_134017
