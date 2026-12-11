import OMAReductions.R_oeis_a088104_R1_H2_R1

/-!
For the initial interval starting at Dusart's threshold, a finite chain of
certified primes suffices. The unrestricted short-interval claim remains above
the upper endpoint.
-/

namespace OMA.R_oeis_a088104_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ x : ℝ, 396738 ≤ x → x < 440000 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * Real.log x ^ 2))

def H2 : Prop :=
  ∀ x : ℝ, 440000 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * Real.log x ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a088104_R1_H2_R1.H1 := by
  intro hbase htail x hx
  by_cases h : x < 440000
  · exact hbase x hx h
  · exact htail x (le_of_not_gt h)

end OMA.R_oeis_a088104_R1_H2_R1_H1_R1
