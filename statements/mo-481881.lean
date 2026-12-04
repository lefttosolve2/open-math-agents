import Mathlib

/-!
# Asymptotic spectrum of a complex Sturm-Liouville differential operator

Source: https://mathoverflow.net/questions/481881
Credit: @bufoproover

For ε > 0, consider the complex Sturm–Liouville operator
ℒε f(x) = ε² f''(x) + i V(x) f(x) on [0, 1], with Neumann conditions
f'(0) = f'(1) = 0. Here i is the imaginary unit, and V is 1 on [0, 1/2)
and −1 on [1/2, 1].

The operator has compact resolvent, and its spectrum consists of eigenvalues
λ_j(ε) indexed by j ∈ ℕ. Each eigenvalue has strictly negative real part and
imaginary part in [−1, 1]. Let L(ε) = sup {Re λ_j(ε) | j ∈ ℕ}, which is
at most zero. The question is whether L(ε) tends to zero as ε tends to zero
through positive values, as the numerical simulations suggest.

The spectrum is represented by the set of eigenvalues, so the order and
repetitions of the natural-number indexing do not affect the supremum.
An eigenvalue is witnessed by a complex-valued function that is nonzero
somewhere on [0, 1], is C¹ on [0, 1], is C² on each closed half separately,
and satisfies the Neumann conditions and the eigenvalue equation. The
equation on the open halves extends to 0 and 1 using the corresponding
one-sided second derivatives, and at 1/2 the formulation uses the
right-hand second derivative, in keeping with the value of V there.
No two-sided second derivative is required at 1/2. The Neumann derivatives
are taken within [0, 1], and values outside [0, 1] do not enter the problem.
-/

namespace OMA.S_mo_481881

noncomputable def V (x : ℝ) : ℝ :=
  if x < (1 / 2 : ℝ) then 1 else -1

noncomputable def neumannEigenvalues (ε : ℝ) : Set ℂ :=
  let interval := Set.Icc (0 : ℝ) 1
  let leftHalf := Set.Icc (0 : ℝ) (1 / 2)
  let rightHalf := Set.Icc (1 / 2 : ℝ) 1
  {z | ∃ f : ℝ → ℂ,
    ContDiffOn ℝ 1 f interval ∧
    ContDiffOn ℝ 2 f leftHalf ∧
    ContDiffOn ℝ 2 f rightHalf ∧
    derivWithin f interval 0 = 0 ∧
    derivWithin f interval 1 = 0 ∧
    (∃ x ∈ interval, f x ≠ 0) ∧
    ∀ x ∈ interval,
      (ε : ℂ) ^ 2 *
          (if x < (1 / 2 : ℝ) then iteratedDerivWithin 2 f leftHalf x
           else iteratedDerivWithin 2 f rightHalf x) +
        Complex.I * (V x : ℂ) * f x = z * f x}

noncomputable def L (ε : ℝ) : ℝ :=
  sSup (Set.image Complex.re (neumannEigenvalues ε))

theorem main :
    Filter.Tendsto L (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  sorry

end OMA.S_mo_481881
