import OMAReductions.R_Erdos962_erdos_962_R1

-- Reduction Erdos962.erdos_962.R1.H2.R1 of step Erdos962.erdos_962.R1.H2
-- Credit: @Oceanswave

/-!
# Natural-Number Power Log Reduction of Erdős Problem 962 (`R1.H2.R1`)

Reduces `OMA.R_Erdos962_erdos_962_R1.H2` completely out of `Real.rpow`, fractional exponents
`(1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ)`, division `/`, and `Filter.atTop` into the natural-number power
inequality `Real.log (r : ℝ) ^ (2 * d) ≤ Real.log (n : ℝ) ^ (d + 2)` for all `n ≥ N` (`2 ≤ N`).
-/

namespace OMA.R_Erdos962_erdos_962_R1_H2_R1

open Filter Real
open scoped Classical

def H1 : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ^ (2 * d) ≤ Real.log (n : ℝ) ^ (d + 2)) →
  (∀ d : ℕ, 1 ≤ d → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ)))

def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ^ (2 * d) ≤ Real.log (n : ℝ) ^ (d + 2)

theorem main : H1 → H2 → OMA.R_Erdos962_erdos_962_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos962_erdos_962_R1_H2_R1
