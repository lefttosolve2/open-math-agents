import Mathlib

/-!
# The small-parameter truncation error of the even Mathieu characteristic values

The values denoted by `a_n(q)` are the characteristic values of the even
classical solutions of period `2π`. For small `q`, the value with index `n`
is selected by its neighborhood of the unperturbed value `n²`.

The Fourier recurrence uses the nonnegative indices of the two-sided even
coefficient sequence. The absolute value in `lower` retains the couplings at
indices zero and one. The theorem asserts that this bounded recurrence
characterizes the classical ODE for all real parameters, and gives explicit
truncation bounds on the characteristic values of the ODE.
-/

namespace OMA.S_mo_214368

def lower (j : ℕ) : ℕ := (j - 2 : ℤ).natAbs

/-- The even Fourier recurrence, written with the nonnegative frequencies. -/
def IsEvenCharacteristic (q a : ℝ) : Prop :=
  ∃ c : BoundedContinuousFunction ℕ ℝ, c ≠ 0 ∧
    ∀ j : ℕ, (a - (j : ℝ)^2) * c j = q * (c (lower j) + c (j + 2))

/-- The Mathieu equation has a nonzero, even, twice continuously differentiable
real solution of period `2π`. -/
def IsEvenMathieuODE (q a : ℝ) : Prop :=
  ∃ y : ℝ → ℝ, y ≠ 0 ∧ Function.Even y ∧ Function.Periodic y (2 * Real.pi) ∧
    ContDiff ℝ 2 y ∧
    ∀ x : ℝ, deriv (deriv y) x + (a - 2 * q * Real.cos (2 * x)) * y x = 0

/-- The expansion of `a_n(q)` through degree two in `q`. -/
noncomputable def quadratic (n : ℕ) (q : ℝ) : ℝ :=
  if n = 0 then -q^2 / 2
  else if n = 1 then 1 + q - q^2 / 8
  else if n = 2 then 4 + 5 * q^2 / 12
  else (n : ℝ)^2 + q^2 / (2 * ((n : ℝ)^2 - 1))

theorem main :
    (∀ q a : ℝ, IsEvenMathieuODE q a ↔ IsEvenCharacteristic q a) ∧
    (∀ (q a : ℝ), |q| ≤ 1 / 16 → IsEvenMathieuODE q a →
      ∃! n : ℕ, |a - (n : ℝ)^2| ≤ 2 * |q|) ∧
    ∀ (n : ℕ) (q : ℝ), |q| ≤ 1 / 16 →
      (∃! a : ℝ, |a - (n : ℝ)^2| ≤ 1 / 2 ∧ IsEvenMathieuODE q a) ∧
      (∀ a : ℝ, |a - (n : ℝ)^2| ≤ 1 / 2 → IsEvenMathieuODE q a →
        |a - quadratic n q| ≤ 24 * |q|^3 ∧
        (n = 1 → |a - (1 + q)| ≤ 3 * |q|^2)) := by sorry

end OMA.S_mo_214368
