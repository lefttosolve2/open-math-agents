import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# An arithmetic interpretation of two integrals of the Riemann Xi function
Source: https://mathoverflow.net/questions/484256
Credit: Rudolph (question and closed forms), @siddsg7 (answer and Lean proof).

The question asks about the right sides of equations (4) and (6), denoted
here by A and B. We take those displayed closed forms as the starting point.
Their identification with the two Xi integrals is given in the question.

For an arithmetic description let r_d(n) count ordered integral representations
of n by d squares, with signs. Group the Gaussian mass on the standard lattice
by squared length n. This gives a convergent series of r_d(n) exp(-π n) for
every d. Using the theta value recalled in (6), A is a linear combination
of the rank-nine and rank-one series, and B uses just the rank-one series.
Only this substitution uses the source's theta evaluation as a premise.

For new information about the two integrals, their values determine π as
the unique root x > B of an explicit degree-nine equation. Together they
carry the same algebraicity information as π and Γ(1/4) over every real
subfield. These conclusions use the closed forms alone.
-/

namespace OMA.S_mo_484256
open Real Filter Finset
noncomputable section

def gauss (n : ℤ) := Real.exp (-π * (n : ℝ)^2)

def theta : ℝ := ∑' n : ℤ, gauss n

def squareNorm {d : ℕ} (v : Fin d → ℤ) : ℕ := ∑ i, (v i).natAbs ^ 2

def repCount (d n : ℕ) : ℕ := Nat.card {v : Fin d → ℤ // squareNorm v = n}

def series (d : ℕ) (n : ℕ) : ℝ := repCount d n * Real.exp (-π * n)

def thetaSeries (d : ℕ) : ℝ := ∑' n : ℕ, series d n

/-- The unweighted integral as given by equation (4). -/
def A : ℝ :=
  Real.Gamma (1/4) * (Real.Gamma (1/4)^8 - 96*π^4) /
    (256*Real.sqrt 2*π^(15/4 : ℝ))

/-- The weighted integral as given by equation (6). -/
def B : ℝ := π * (1 - Real.Gamma (1/4)/(2*Real.sqrt 2*π^(3/4 : ℝ)))

/-- The theta evaluation recalled in equation (6). -/
def ThetaValue : Prop := theta = Real.Gamma (1/4)/(Real.sqrt 2*π^(3/4 : ℝ))

def Claim : Prop :=
  (∀ d n : ℕ, Finite {v : Fin d → ℤ // squareNorm v = n}) ∧
  (∀ d : ℕ, HasSum (series d) (theta^d)) ∧
  (ThetaValue →
    A = π^3 / 16 * thetaSeries 9 - (3*π/8)*thetaSeries 1 ∧
    B = π * (1 - thetaSeries 1/2)) ∧
  0 < A ∧ 0 < B ∧ B < π ∧
  (∀ x : ℝ, B < x → (128 * (x-B)^9 = (4*A + 3*(x-B))*x^6 ↔ x = π)) ∧
  (∀ K : Subfield ℝ, (IsAlgebraic K A ∧ IsAlgebraic K B) ↔
    (IsAlgebraic K π ∧ IsAlgebraic K (Real.Gamma (1/4))))

theorem main : Claim := by
  sorry

end
end OMA.S_mo_484256
