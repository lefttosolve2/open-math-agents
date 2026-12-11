import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Analytical Chebyshev `ψ → θ → Prime` Short-Interval Reduction (`500 · 10 ^ 21 < x ≤ 10 ^ 27`)

Reduces `TernaryGoldbachConjecture...H4` (`500 * 10 ^ 21 < x ≤ 10 ^ 27`) to:
* `H1`: Unconditional Chebyshev `|ψ - θ|` prime-power bound (`< 10 ^ 16`) and prime extraction from
  `θ(x - (4 * 10 ^ 18 - 3)) < θ(x)`,
* `H2`: Short-interval von Mangoldt positivity `10 ^ 16 ≤ ψ(x) - ψ(x - (4 * 10 ^ 18 - 3))`
  (requiring only `0.25%` of the expected weight `4 · 10 ^ 18`).
-/

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ x : ℕ, 500 * 10 ^ 21 < x → x ≤ 10 ^ 27 →
    |Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ)| +
      |Chebyshev.psi (((x - (4 * 10 ^ 18 - 3) : ℕ) : ℝ)) -
        Chebyshev.theta (((x - (4 * 10 ^ 18 - 3) : ℕ) : ℝ))| < (10 ^ 16 : ℝ) ∧
    (Chebyshev.theta (((x - (4 * 10 ^ 18 - 3) : ℕ) : ℝ)) < Chebyshev.theta (x : ℝ) →
      ∃ p, Nat.Prime p ∧ p ≤ x ∧ x ≤ p + (4 * 10 ^ 18 - 4))

def H2 : Prop :=
  ∀ x : ℕ, 500 * 10 ^ 21 < x → x ≤ 10 ^ 27 →
    (10 ^ 16 : ℝ) ≤ Chebyshev.psi (x : ℝ) - Chebyshev.psi (((x - (4 * 10 ^ 18 - 3) : ℕ) : ℝ))

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro hbridge hpsi x hlo hhi
  obtain ⟨herr, hextract⟩ := hbridge x hlo hhi
  have hdiff := hpsi x hlo hhi
  have h1 := le_abs_self (Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ))
  have h2 := neg_le_abs (Chebyshev.psi (((x - (4 * 10 ^ 18 - 3) : ℕ) : ℝ)) -
    Chebyshev.theta (((x - (4 * 10 ^ 18 - 3) : ℕ) : ℝ)))
  have htheta_gt : Chebyshev.theta (((x - (4 * 10 ^ 18 - 3) : ℕ) : ℝ)) < Chebyshev.theta (x : ℝ) := by
    linarith
  exact hextract htheta_gt

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
