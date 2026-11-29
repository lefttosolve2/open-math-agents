import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! A computable geometric tail bound for the hitting time of a terminal
state in a finite Markov chain. The matrix is the restriction of the
transition matrix to the other states. The row sum of its n-th power is
the probability of surviving n transitions without hitting the terminal state.

Source: https://mathoverflow.net/questions/109563
-/

namespace OMA.S_mo_109563

open Filter Topology

def survival {S : Type} [Fintype S] [DecidableEq S]
    (K : Matrix S S ℝ) (n : ℕ) (x : S) : ℝ := ∑ y, (K ^ n) x y

theorem main :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (K : Matrix S S ℝ),
    (∀ x y, 0 ≤ K x y) → (∀ x, ∑ y, K x y ≤ 1) →
    (∀ x, Tendsto (fun n => survival K n x) atTop (𝓝 0)) →
    (∃ b : ℕ, 0 < b ∧ ∀ x, survival K b x ≤ 1 / 2) ∧
    (∀ b : ℕ, (∀ x, survival K b x ≤ 1 / 2) →
      ∀ k x, survival K (k * b) x ≤ (1 / 2 : ℝ) ^ k) := by sorry

end OMA.S_mo_109563
