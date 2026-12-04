import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# MO-487511: An explicit Chebyshev factorial certificate

Source: https://mathoverflow.net/questions/487511
Credit for the Lean statement: @whyqqe

The question asks whether a short elementary Chebyshev-type argument can
underpin Rosser's classical global bound for the second Chebyshev function.
This target specifies a finite set of Möbius weights and a running deficit
majorant. It asks for the associated explicit tail estimate, together with
the global inequality and the location of its maximum. The global inequality
itself is classical. Related stronger asymptotic estimates were proved by
Diamond and Erdős and by Costa Pereira.
-/

open scoped BigOperators

namespace OMA.S_mo_487511

noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

noncomputable def weight (d : ℕ) : ℝ :=
  if d = 275 then
    -275 * ∑ j ∈ Finset.Icc 1 274, (ArithmeticFunction.moebius j : ℝ) / j
  else
    ArithmeticFunction.moebius d

noncomputable def kernel (k : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 275, weight d * (k / d : ℕ)

noncomputable def runningDeficit : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (runningDeficit k) (1 - kernel (k + 1))

noncomputable def majorant (k : ℕ) : ℝ :=
  if k ≤ 55000 then runningDeficit k
  else 1 + ∑ d ∈ Finset.Icc 1 275, max 0 (weight d)

noncomputable def weightedFactorials (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 275, weight d * Real.log (Nat.factorial ⌊x / d⌋₊)

noncomputable def deficitCost : ℝ :=
  ∑ k ∈ Finset.Icc 1 55001, (majorant k - majorant (k - 1)) / k

theorem main :
    (∀ x : ℝ, 275 ≤ x →
      psi x - weightedFactorials x ≤ 2 * Real.log 2 * deficitCost * x) ∧
    deficitCost < (212 : ℝ) / 10000 ∧
    (∀ x : ℝ, 300000 ≤ x → psi x / x < (10384 : ℝ) / 10000) ∧
    psi 113 / 113 < (1038821 : ℝ) / 1000000 ∧
    (∀ x : ℝ, 0 < x →
      psi x / x ≤ psi 113 / 113 ∧ (psi x / x = psi 113 / 113 ↔ x = 113)) := by
  sorry

end OMA.S_mo_487511
