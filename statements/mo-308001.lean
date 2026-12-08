import Mathlib

/-!
# Structure constants of su(N): one-index contractions of the d-tensor
Source: https://mathoverflow.net/questions/308001

Let `T a` (`a` ranging over `N^2 - 1` indices) be Hermitian traceless `N x N` matrices with
`Tr (T a * T b) = 1/2 * delta`, with anticommutators
`{T a, T b} = (1/N) delta I + sum_c d a b c * T c` and commutators `[T a, T b] = i sum_c f a b c * T c`.
The asker wants (1) a formula for `d` itself and (2) a formula for the one-index contraction
`sum_a d a b c * d a g h`. We prove:
* `d a b c = 2 Tr({T a, T b} T c)` (explicit expression for `d`, and `d` is totally symmetric);
* `sum_a d a b c * d a g h = 2 Tr({T b, T c} {T g, T h}) - (2/N) delta_bc delta_gh`;
* the identity relating the contraction of two `f`'s to the one-index contractions of `d`:
  `sum_e f a b e f c d e = (2/N)(delta_ac delta_bd - delta_ad delta_bc)
     + sum_e (d a c e d b d e - d b c e d a d e)`.
The last identity is the standard (Haber / Macfarlane) relation; the contraction of one index of two
`d`'s is therefore not a combination of deltas alone but is governed by these trace formulas.
-/

namespace OMA.S_mo_308001

open Matrix

theorem main : ∀ (N : ℕ), 2 ≤ N →
    ∀ (T : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ)
      (d f : Fin (N ^ 2 - 1) → Fin (N ^ 2 - 1) → Fin (N ^ 2 - 1) → ℂ),
    (∀ a, (T a).IsHermitian) →
    (∀ a, Matrix.trace (T a) = 0) →
    (∀ a b, Matrix.trace (T a * T b) = if a = b then (1 / 2 : ℂ) else 0) →
    (∀ a b, T a * T b + T b * T a =
      (if a = b then (1 / (N : ℂ)) else 0) • (1 : Matrix (Fin N) (Fin N) ℂ)
        + ∑ c, d a b c • T c) →
    (∀ a b, T a * T b - T b * T a = Complex.I • ∑ c, f a b c • T c) →
    (∀ a b c, d a b c = 2 * Matrix.trace ((T a * T b + T b * T a) * T c)) ∧
    (∀ a b c, d a b c = d c a b ∧ d a b c = d b a c) ∧
    (∀ b c g h, ∑ a, d a b c * d a g h =
      2 * Matrix.trace ((T b * T c + T c * T b) * (T g * T h + T h * T g))
        - (2 / (N : ℂ)) * (if b = c then 1 else 0) * (if g = h then 1 else 0)) ∧
    (∀ a b c e, ∑ g, f a b g * f c e g =
      (2 / (N : ℂ)) * ((if a = c then 1 else 0) * (if b = e then 1 else 0)
        - (if a = e then 1 else 0) * (if b = c then 1 else 0))
      + ∑ g, (d a c g * d b e g - d b c g * d a e g)) := by
  sorry

end OMA.S_mo_308001
