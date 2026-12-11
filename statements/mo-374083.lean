import Mathlib

/-!
# Limits of the normalised convergents of the continued fraction [1; x, x^2, x^3, ...]
Source: https://mathoverflow.net/questions/374083

The asker defines the convergents `P_k / Q_k` of `[1; x, x^2, x^3, ...]` by the recurrences
`P_k = x^k P_{k-1} + P_{k-2}` (`P_0 = 1`, `P_1 = x + 1`) and
`Q_k = x^k Q_{k-1} + Q_{k-2}` (`Q_0 = 1`, `Q_1 = x`), and observes empirically that
`P_k = mu_k * R_inf * x^(k(k+1)/2)`, `Q_k = eta_k * x^(k(k+1)/2)`,
`P_k - Q_k = tau_k * x^((k-1)(k+2)/2)`.  He asks for the limits of `mu_k, eta_k, tau_k`.

Claim (for every real `x > 1`): the convergents `P_k / Q_k` converge to some `R_inf > 1`, the
normalised sequences `eta_k` and `mu_k` both converge to the SAME limit `L >= 1`
(so `mu_k - eta_k -> 0`), and `tau_k` converges to `x * L * (R_inf - 1)`.
-/

namespace OMA.S_mo_374083

/-- Numerators of the convergents of `[1; x, x^2, x^3, ...]`. -/
def P : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x + 1
  | (k + 2), x => x ^ (k + 2) * P (k + 1) x + P k x

/-- Denominators of the convergents of `[1; x, x^2, x^3, ...]`. -/
def Q : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | (k + 2), x => x ^ (k + 2) * Q (k + 1) x + Q k x

theorem main : ∀ x : ℝ, 1 < x →
    ∃ L R : ℝ, 1 ≤ L ∧ 1 < R ∧
      Filter.Tendsto (fun k : ℕ => P k x / Q k x) Filter.atTop (nhds R) ∧
      Filter.Tendsto (fun k : ℕ => Q k x / x ^ (k * (k + 1) / 2)) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun k : ℕ => P k x / (R * x ^ (k * (k + 1) / 2))) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun k : ℕ => (P k x - Q k x) / x ^ ((k - 1) * (k + 2) / 2))
        Filter.atTop (nhds (x * L * (R - 1))) := by
  sorry

end OMA.S_mo_374083
