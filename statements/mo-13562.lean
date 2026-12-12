import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Geometric evaluation of Shintani cone zeta sums
Source: https://mathoverflow.net/questions/13562
Credit: user3628 (question), @siddsg7 (dyadic polynomial evaluation).

For an arbitrary complex square matrix with entries in the open right
half-plane take c to be any positive lower bound for their real parts and
U any upper bound for all absolute row sums. We treat positive integer
exponents. At k=1 there is no absolute convergence. The algorithm works
for k ≥ 2. We index the positive coordinates by nⱼ+1.

On each dyadic shell approximate each reciprocal linear form by its
complex conjugate times a geometric sum in the squared modulus.
The resulting polynomial can be summed over a box by taking products of
ordinary one-variable power sums. This avoids multidimensional integration.
Power sums can be computed by the doubling recurrence below, without
traversing the entire interval. The estimate controls the two errors
independently, cutting off the shells at D and the geometric polynomials
at N terms. It tends to zero geometrically as D,N increase. Polynomial
expansion can still be expensive in high dimension.
-/
namespace OMA.S_mo_13562
open Finset MvPolynomial Filter
open scoped Topology
noncomputable section
variable {m : ℕ}

def form (a : Fin m → ℂ) (n : Fin m → ℕ) : ℂ :=
  ∑ j, a j * (n j + 1 : ℂ)

def summand (a : Fin m → Fin m → ℂ) (k : ℕ) (n : Fin m → ℕ) : ℂ :=
  ∏ i, (form (a i) n)⁻¹ ^ k

def linear (a : Fin m → ℂ) : MvPolynomial (Fin m) ℂ :=
  ∑ j, C (a j) * X j

def reciprocal (a : Fin m → ℂ) (R : ℝ) (N : ℕ) : MvPolynomial (Fin m) ℂ :=
  let p := linear a
  let q := linear (fun j => (starRingEnd ℂ) (a j))
  let B : MvPolynomial (Fin m) ℂ := C (((↑R : ℂ) ^ 2)⁻¹)
  q * B * ∑ l ∈ range N, (1 - p * q * B) ^ l

def powerSum (L e : ℕ) : ℂ := ∑ j ∈ range L, (j + 1 : ℂ) ^ e

def momentSum (P : MvPolynomial (Fin m) ℂ) (L : ℕ) : ℂ :=
  ∑ e ∈ P.support, coeff e P * ∏ i, powerSum L (e i)

def side : ℕ → ℕ
  | 0 => 0
  | h+1 => 2 ^ (h+1)

def shellPoly (a : Fin m → Fin m → ℂ) (k : ℕ) (U : ℝ) (N h : ℕ) :
    MvPolynomial (Fin m) ℂ :=
  ∏ i, reciprocal (a i) (U * (2 * 2 ^ h)) N ^ k

def approximation (a : Fin m → Fin m → ℂ) (k : ℕ) (U : ℝ) (N D : ℕ) : ℂ :=
  ∑ h ∈ range D, (momentSum (shellPoly a k U N h) (side (h+1)) -
    momentSum (shellPoly a k U N h) (side h))

def ratio (c U : ℝ) := 1 - (c / (2 * U)) ^ 2
def bound (m k : ℕ) (c : ℝ) := 2 ^ (m+1) / c ^ (k*m)

def Claim : Prop :=
  ∀ m k : ℕ, 0 < m → 2 ≤ k → ∀ (a : Fin m → Fin m → ℂ) (c U : ℝ),
    0 < c → c ≤ U → (∀ i j, c ≤ (a i j).re) → (∀ i, ∑ j, ‖a i j‖ ≤ U) →
    (∀ L e, powerSum (L + L) e = powerSum L e +
      ∑ i ∈ range (e+1), powerSum L i * (L : ℂ) ^ (e-i) * (e.choose i : ℂ)) ∧
    ¬ Summable (summand a 1) ∧ Summable (summand a k) ∧ 0 ≤ ratio c U ∧ ratio c U < 1 ∧
    (∀ N D : ℕ, ‖(∑' n, summand a k n) - approximation a k U N D‖ ≤
      bound m k c * ((1 / 2 : ℝ)^D + (↑(k*m) : ℝ) * ratio c U ^ N)) ∧
    Tendsto (fun D => approximation a k U D D) atTop (𝓝 (∑' n, summand a k n))

theorem main : Claim := by
  sorry
end
end OMA.S_mo_13562
