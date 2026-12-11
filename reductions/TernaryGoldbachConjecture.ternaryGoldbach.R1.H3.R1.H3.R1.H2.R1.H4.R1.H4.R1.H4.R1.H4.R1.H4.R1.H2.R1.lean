import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Local Short-Interval von Mangoldt Sum Reduction (`500 · 10 ^ 21 < x ≤ 10 ^ 27`)

Reduces `TernaryGoldbachConjecture...H4.R1.H2` (`500 * 10 ^ 21 < x ≤ 10 ^ 27`) to:
* `H1`: Unconditional identity collapsing `ψ(x) - ψ(y)` (`y ≤ x`) into the exact local short-interval
  von Mangoldt sum `∑_{n ∈ Ioc y x} Λ(n)`,
* `H2`: Short-interval von Mangoldt positivity `10 ^ 16 ≤ ∑_{n ∈ Ioc (x - (4·10¹⁸ - 3)) x} Λ(n)`.
-/

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ x y : ℕ, y ≤ x →
    Chebyshev.psi (x : ℝ) - Chebyshev.psi (y : ℝ) =
      ∑ n ∈ Finset.Ioc y x, vonMangoldt n

def H2 : Prop :=
  ∀ x : ℕ, 500 * 10 ^ 21 < x → x ≤ 10 ^ 27 →
    (10 ^ 16 : ℝ) ≤ ∑ n ∈ Finset.Ioc (x - (4 * 10 ^ 18 - 3)) x, vonMangoldt n

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro hloc hpos x hlo hhi
  rw [hloc x (x - (4 * 10 ^ 18 - 3)) (Nat.sub_le _ _)]
  exact hpos x hlo hhi

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
