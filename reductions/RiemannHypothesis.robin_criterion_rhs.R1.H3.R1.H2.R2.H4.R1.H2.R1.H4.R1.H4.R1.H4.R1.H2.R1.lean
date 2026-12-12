import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Convergent Prime-Power Mertens Defect Separation (`1,000,000 ≤ H` to `∞`)

Reduces `RiemannHypothesis.robin_criterion_rhs...H4.R1.H2` (`1,000,000 ≤ H`) to:
* `H1`: Unconditional summability and upper-bound separation of the nonlinear Mertens prime-power
  defect `∑_{p ≤ H} -log(1 - 1/p) ≤ (∑_{p ≤ H} 1/p) + ∑' n, mertensDefect n` for all `H`,
* `H2`: Pure linear harmonic prime sum & Chebyshev `θ(H)` Meissel–Mertens bound for `H ≥ 10⁶`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1

open Real Finset
open scoped BigOperators

def H1 : Prop :=
  Summable (fun n : ℕ => if n.Prime then -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ) else 0) ∧
  ∀ N : ℕ,
    (∑ p ∈ Nat.primesLE N, -Real.log (1 - 1 / (p : ℝ))) ≤
      (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) +
        ∑' n : ℕ, (if n.Prime then -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ) else 0)

def H2 : Prop :=
  ∀ H : ℝ, 1000000 ≤ H →
    ((∑ p ∈ Nat.primesLE ⌊H⌋₊, 1 / (p : ℝ)) - Real.log (Real.log H) -
      (eulerMascheroniConstant -
        ∑' n : ℕ, (if n.Prime then -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ) else 0))) +
      (H - Chebyshev.theta H) / (H * Real.log H) ≤
      (11 / 5 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  rintro ⟨_hsum, hsep⟩ hmeissel H hH
  have hb := hsep ⌊H⌋₊
  have hm := hmeissel H hH
  linarith

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
