import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Arithmetic series for the reciprocal-zeta integral
Source: https://mathoverflow.net/questions/402657
Credit: H. A. Helfgott (question and Plancherel formula), juan (proposed
divisor series), @siddsg7 (proof, centering and quantitative bounds).

The question asks for a more closed expression for the moment of
1/ζ(1+it) with weight dt/(2πt²). We start from the author's Plancherel
identity. In that identity the integral below 1 vanishes and mass n is
the integral from 1 to n. Thus its limit I is the requested integral.

Our first answer, using just the existence of this finite integral, is
  I = lim_{N→∞} ∑_{a≤N} (μ(a)/a) (1 - ∑_{b≤a} μ(b)/b log(a/b)).
The formula uses natural ordering. The proof derives m(n) → 0 from finite
energy. Möbius inversion against harmonic numbers controls the boundary
term without invoking a prime number theorem.

We also justify juan's series with the cutoff ab ≤ N, equivalently the
triangular sum in the statement. The two orientations of each unequal
pair cancel the prefactor 1/2 in that proposal. The logarithm in triangle
is log(a/b), so the sign is the negative of log(b/a).

This second result and the absolute summability and error bounds for the
first use the classical smoothed estimate quoted in the source discussion.
We state it explicitly with exponent six and L n = 1 + H_n, comparable
to 1 + log n. The proof recovers an unsmoothed estimate by comparing two
nearby values before making any passage to an infinite series.
-/

namespace OMA.S_mo_402657
open Real Finset Filter
noncomputable section

def c (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ) / k

def m (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, c k

def smooth (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, c k * (Real.log n - Real.log k)

def L (n : ℕ) : ℝ := 1 + ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹

def centered (n : ℕ) : ℝ := c n * (1 - smooth n)

def energy (n : ℕ) : ℝ :=
  ∑ k ∈ range n, m k ^ 2 * (Real.log (k+1 : ℕ) - Real.log k)

def triangle (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (Nat.sqrt N), c a *
    ∑ b ∈ Ioc a (N/a), c b * (Real.log a - Real.log b)

def Estimates (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    |smooth n - 1| ≤ C / L n ^ 2 ∧ |m n| ≤ C / L n ^ 3

def mass (n : ℕ) : ℝ :=
  ∫ x in (1 : ℝ)..(n : ℝ), m ⌊x⌋₊ ^ 2 * x⁻¹

def SmoothedEstimate (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |smooth n - 1| ≤ C / L n ^ 6

def D (C : ℝ) := 2*C + 1 + 6*Real.exp 2

def Claim : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    mass n = (∑ k ∈ Icc 1 n, centered k) + m n * (smooth n - 1)) ∧
  (∀ I : ℝ, Tendsto mass atTop (nhds I) →
    Tendsto (fun n => ∑ k ∈ Icc 1 n, centered k) atTop (nhds I)) ∧
  (∀ C : ℝ, SmoothedEstimate C →
    Estimates (D C) ∧ Summable (fun k => |centered k|) ∧
    (∀ n : ℕ, |(∑' k, centered k) - ∑ k ∈ Icc 1 n, centered k| ≤ D C / L n) ∧
    (∀ N : ℕ, |triangle N - ∑' k, centered k| ≤ 3*D C / L (Nat.sqrt N)) ∧
    Tendsto mass atTop (nhds (∑' k, centered k)) ∧
    Tendsto triangle atTop (nhds (∑' k, centered k)))

theorem main : Claim := by
  sorry

end
end OMA.S_mo_402657
