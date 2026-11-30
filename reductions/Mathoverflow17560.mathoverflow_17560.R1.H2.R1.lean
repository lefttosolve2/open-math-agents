import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1

-- Reduction Mathoverflow17560.mathoverflow_17560.R1.H2.R1 of step Mathoverflow17560.mathoverflow_17560.R1.H2
-- Credit: @Oceanswave

/-!
# Integer-Logarithmic Elimination of the Real Exponent (`Mathoverflow17560`)

Eliminates the real variable `x : ℝ`, `Real.rpow`, and `Irrational x` from
`OMA.R_Mathoverflow17560_mathoverflow_17560_R1.H2`: if `(2 : ℝ) ^ x = m` and `(3 : ℝ) ^ x = k`
for irrational `x`, then `x > 0` forces `2 ≤ m` and `2 ≤ k`, irrationality precludes any
multiplicative relation `m ^ b = 2 ^ a` (`0 < b`), and taking logarithms yields
`Real.log (m : ℝ) * Real.log 3 = Real.log (k : ℝ) * Real.log 2`.
-/

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1

def H1 : Prop :=
  (∀ m k : ℕ, 2 ≤ m → 2 ≤ k → (∀ a b : ℕ, 0 < b → m ^ b ≠ 2 ^ a) →
    Real.log (m : ℝ) * Real.log 3 ≠ Real.log (k : ℝ) * Real.log 2) →
  (∀ x : ℝ, Irrational x → (∃ m : ℕ, (2 : ℝ) ^ x = m) → (∃ m : ℕ, (3 : ℝ) ^ x = m) → False)

def H2 : Prop :=
  ∀ m k : ℕ, 2 ≤ m → 2 ≤ k → (∀ a b : ℕ, 0 < b → m ^ b ≠ 2 ^ a) →
    Real.log (m : ℝ) * Real.log 3 ≠ Real.log (k : ℝ) * Real.log 2

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1
