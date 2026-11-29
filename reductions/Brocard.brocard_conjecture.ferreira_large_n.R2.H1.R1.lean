import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R2
import Mathlib

-- Reduction of Brocard.brocard_conjecture.ferreira_large_n.R2.H1
-- Credit: @vantawhiteout
-- Splits on the parity of m: each branch asks for a prime in the interval (m^2, (m+1)^2).

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H1_R1

def H1 : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, Even m → ∃ r : ℕ, r.Prime ∧ m ^ 2 < r ∧ r < (m + 1) ^ 2

def H2 : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, Odd m → ∃ r : ℕ, r.Prime ∧ m ^ 2 < r ∧ r < (m + 1) ^ 2

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with m hm1 hm2
  by_cases h : Even m
  · exact hm1 h
  · exact hm2 (Nat.not_even_iff_odd.mp h)

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H1_R1
