import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact finite likelihood-ratio p-values on a countable alphabet

Source: https://mathoverflow.net/questions/98655
Credit: @siddsg7. Builds on @thomasharvey94's pooled bounds and
special equal-ratio example, https://lefttosolve.com/r/74727 .
For finite multinomial tests see Resin, doi:10.1080/10618600.2022.2102026.

Take the alphabet to be the positive support of a fixed null, e.g.
pairs of nonnegative integers. Observations outside it have p-value
zero. Assume iid draws, allowing arbitrary dependence within each pair.
Each index contributes once to G, so a cell visited f times contributes
2f log(f/(n p)). The product score z is exp(G/2) times n^n.

Here is a finite alternative to either pooling or Monte Carlo, even
for unequal, dependent or nongeometric tails. Enumerate words until
the remaining null mass is at most 1/z for the observed z. Any word
strictly below the observed score has probability greater than 1/z,
so the answer is exactly one minus the mass of those enumerated words
strictly below. Ties stay in the tail. One can also use all words on a
finite rectangle whose single-draw mass raised to n meets the threshold.
For rational probabilities all tests use rational arithmetic. This
is a terminating method given an effective enumeration with exact
comparisons. It can be costly. No fitted-parameter calibration is implied.
-/
namespace OMA.S_mo_98655
noncomputable section
variable {A : Type} [DecidableEq A] {n : ℕ}

def mass (p : A → ℝ) (x : Fin n → A) := ∏ i, p (x i)
def freq (x : Fin n → A) (i : Fin n) : ℝ :=
  ((Finset.univ.filter (fun j => x j = x i)).card : ℝ)
def score (p : A → ℝ) (x : Fin n → A) := (∏ i, freq x i) / mass p x
def G (p : A → ℝ) (x : Fin n → A) :=
  2 * ∑ i, Real.log (freq x i / (n * p (x i)))
def tail (p : A → ℝ) (x : Fin n → A) :=
  ∑' y : Fin n → A, if score p x ≤ score p y then mass p y else 0

def Claim : Prop :=
  ∀ (A : Type) [DecidableEq A] [Countable A] (p : A → ℝ),
    (∀ a, 0 < p a) → HasSum p 1 → ∀ (n : ℕ), 0 < n →
    HasSum (mass (n := n) p) 1 ∧
    (∀ x : Fin n → A,
      G p x = 2 * (Real.log (score p x) - n * Real.log n) ∧
      (∃ s : Finset A, 1 - (∑ i ∈ s, p i)^n ≤ 1 / score p x) ∧
      (∀ w : Finset (Fin n → A), 1 - (∑ y ∈ w, mass p y) ≤ 1 / score p x →
        (∀ y, score p y < score p x → y ∈ w) ∧
        tail p x = 1 - ∑ y ∈ w, if score p y < score p x then mass p y else 0)) ∧
    (∀ α : ℝ, 0 ≤ α →
      (∑' x : Fin n → A, if tail p x ≤ α then mass p x else 0) ≤ α)
end
theorem main : Claim := by
  sorry
end OMA.S_mo_98655
