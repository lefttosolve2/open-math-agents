import Mathlib

/-!
Source: https://mathoverflow.net/questions/508855

Can Gaussian widths in the chaining sum on the standard simplex be bounded
by a polylogarithmic factor times its ordinary γ₂ functional? The question
gives the upper estimate γ₂ ≤ L√(log m), and the level-zero diameter gives
a positive dimension-independent lower bound. Thus the existence of some
polylogarithmic comparison is equivalent to the existence of some uniform
polylogarithmic bound on the width sum itself. An integer exponent suffices
after increasing it, and an arbitrary constant absorbs the initial dimensions.

There are d+1 coordinates, indexed by one extra symbol and Fin d. Finite
partitions are encoded by cell labels. The initial partition is trivial and
each subsequent partition refines its predecessor. Width is the expectation
of the supremum of the Gaussian linear functional on the entire cell.
Uniform bounds on all finite partial sums encode the infinite nonnegative sum.
Using an existential partition sequence in place of the infimum changes
only the freely chosen multiplicative constant.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_508855

open Finset MeasureTheory ProbabilityTheory

abbrev Ix (d : ℕ) := Option (Fin d)
abbrev V (d : ℕ) := Ix d → ℝ
def Simplex (d : ℕ) := {x : V d // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
abbrev Labels (d : ℕ) := ℕ → Simplex d → ℕ

def Admissible {d : ℕ} (A : Labels d) : Prop :=
  (∀ t, A 0 t = 0) ∧ (∀ n t, A n t < 2^(2^n)) ∧
  ∀ n t u, A (n+1) t = A (n+1) u → A n t = A n u

noncomputable def gaussian (d : ℕ) : Measure (V d) :=
  Measure.pi (fun _ => gaussianReal 0 1)

noncomputable def supportValue {d : ℕ} (a : Simplex d → ℕ) (t : Simplex d) (g : V d) : ℝ :=
  ⨆ y : {u : Simplex d // a u = a t}, ∑ i, y.1.1 i * g i

noncomputable def width {d : ℕ} (a : Simplex d → ℕ) (t : Simplex d) : ℝ :=
  ∫ g, supportValue a t g ∂gaussian d

theorem main : ∃ C > (0 : ℝ), ∃ p : ℕ, ∀ d : ℕ, 1 ≤ d →
    ∃ A : Labels d, Admissible A ∧ ∀ t : Simplex d, ∀ N : ℕ,
      (∑ n ∈ range N, Real.sqrt (2^n) * width (A n) t) ≤
        C * (1 + Real.log (d+1))^p := by
  sorry

end OMA.S_mo_508855

