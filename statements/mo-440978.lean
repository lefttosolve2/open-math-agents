import Mathlib

/-!
# Is a discrete harmonic function bounded below on a large portion of $\mathbb{Z}^2$ constant?

Source: https://mathoverflow.net/questions/440978
Credit: @myonlinecode1988

Background (Buhovsky, Logunov, Malinnikova, Sodin, Duke Math. J. 2022,
https://doi.org/10.1215/00127094-2021-0037): there is `ε > 0` such that every harmonic `u` on `ℤ²`
with `|Q_N ∩ {|u| ≤ 1}| ≥ (1 - ε) |Q_N|` for all `N ≥ N₀` (some `N₀ > 0`) is constant, where
`Q_N = {(n, m) : |n|, |m| ≤ N}`.

The MathOverflow question asks whether the result is still true when `u` is only bounded above
(rather than bounded) on a `(1 - ε)` portion of `ℤ²`, i.e. with `{|u| ≤ 1}` replaced by `{u ≤ 1}`.
(The title says bounded below; the two are equivalent via `u ↦ -u`.)

This is an OPEN YES/NO QUESTION of the source, not a claim made by it. `main` states the
affirmative answer; a proof of `main` or of its negation both settle the question.

Conventions: `u : ℤ × ℤ → ℝ` is (discrete) harmonic when its value at every point is the mean of
its values at the four lattice neighbours; `ε ∈ (0,1)` as in the source.
-/

namespace OMA.S_mo_440978

/-- The square `Q_N = {(n, m) : |n|, |m| ≤ N}` in `ℤ²`, of size `(2N+1) × (2N+1)`. -/
noncomputable def Q (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

/-- `u` is a discrete harmonic function on `ℤ²`: each value is the mean of the four neighbours. -/
def IsHarmonic (u : ℤ × ℤ → ℝ) : Prop :=
  ∀ n m : ℤ, u (n, m) = (u (n + 1, m) + u (n - 1, m) + u (n, m + 1) + u (n, m - 1)) / 4

open Classical in
/-- `u` is bounded above by 1 on a `(1 - ε)` portion of `ℤ²`: for some `N₀ > 0`,
`|Q_N ∩ {u ≤ 1}| ≥ (1 - ε) |Q_N|` for all `N ≥ N₀`. -/
def BoundedAboveOnPortion (ε : ℝ) (u : ℤ × ℤ → ℝ) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    (1 - ε) * ((Q N).card : ℝ) ≤ (((Q N).filter (fun p => u p ≤ 1)).card : ℝ)

theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ u : ℤ × ℤ → ℝ, IsHarmonic u → BoundedAboveOnPortion ε u →
      ∃ c : ℝ, ∀ p : ℤ × ℤ, u p = c := by
  sorry

end OMA.S_mo_440978
