import OMAReductions.R_Erdos322_erdos_322_R1

-- Reduction Erdos322.erdos_322.R1.H2.R1 of step Erdos322.erdos_322.R1.H2
-- Credit: @Wrosoly
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 322, exponent tail: split small exponents

The representation-count statements for different exponents are independent. Isolate the first
three concrete exponents, leaving only the higher tail uniform.
-/

namespace OMA.R_Erdos322_erdos_322_R1_H2_R1

open Erdos322

/-- Exponent `k = 4`. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < representationCount 4 n}.Infinite

/-- Exponent `k = 5`. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < representationCount 5 n}.Infinite

/-- Exponent `k = 6`. -/
def H3 : Prop :=
  ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < representationCount 6 n}.Infinite

/-- Exponents `k ≥ 7`. -/
def H4 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos322_erdos_322_R1.H2 := by
  intro h4 h5 h6 htail k hk
  rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k by omega) with rfl | rfl | rfl | hk7
  · exact h4
  · exact h5
  · exact h6
  · exact htail k hk7

end OMA.R_Erdos322_erdos_322_R1_H2_R1
