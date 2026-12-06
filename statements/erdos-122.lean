import Mathlib

/-!
# Erdős Problem 122

Source: https://www.erdosproblems.com/122
Credit: @experimental-penguin

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_erdos_122

-- The source asks: for which number-theoretic functions f is it true that, for any F(n) with
-- F(n)/f(n) -> 0 for almost all n, there are infinitely many x such that
-- #{n in Nat : n + f(n) in (x, x + F(x))} / F(x) -> infinity?
-- Erdős, Pomerance and Sárközy prove the claim for tau (the divisor function) and omega
-- (the number of distinct prime divisors); Erdős states it probably fails for phi (Euler's
-- totient) or sigma (the sum-of-divisors function).  The open truth-valued claim is the
-- failure for phi, stated below as the negation of the property for Nat.totient.
--
-- Conventions (standard reading, documented; the source leaves them implicit):
--   * f and F are number-theoretic functions, read as Nat -> Nat, with positive widths F x;
--   * the almost-all ratio condition F(n)/f(n) -> 0 is read as the filter limit
--     Filter.Tendsto (fun n => F n / f n) atTop (nhds 0);
--   * infinitely many x is read as Filter.Frequently atTop;
--   * the count is Nat.card of the subtype of n with n + f n in the open interval
--     (x, x + F(x)) of the reals, and the quotient is taken in the reals.

noncomputable def normalizedCount (f F : ℕ → ℕ) (x : ℕ) : ℝ :=
  (Nat.card {n : ℕ // (n + f n : ℝ) ∈ Set.Ioo (x : ℝ) ((x + F x : ℕ) : ℝ)} : ℝ) / (F x : ℝ)

def HasErdosProperty (f : ℕ → ℕ) : Prop :=
  ∀ F : ℕ → ℕ, (∀ n : ℕ, 0 < F n) →
    Filter.Tendsto (fun n : ℕ => (F n : ℝ) / (f n : ℝ)) Filter.atTop (nhds 0) →
      ∀ B : ℝ, Filter.Frequently (fun x : ℕ => B < normalizedCount f F x) Filter.atTop

theorem main : ¬ HasErdosProperty Nat.totient := by
  sorry

end OMA.S_erdos_122
