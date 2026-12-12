import OMAReductions.R_oeis_a089381_R1_H2_R1

namespace OMA.R_oeis_a089381_R1_H2_R1_H2_R1

open OMA.S_oeis_a089381
open scoped Function

/-- Every starting value from 181 through 20000 eventually cycles. -/
def H1 : Prop := ∀ n : ℕ, 180 < n → n ≤ 20000 →
  ∃ i p : ℕ, 0 < p ∧ P^[i + p] n = P^[i] n

/-- The starting values beyond 20000. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n →
  ∃ i p : ℕ, 0 < p ∧ P^[i + p] n = P^[i] n

theorem main : H1 → H2 → OMA.R_oeis_a089381_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  exact (le_or_gt n 20000).elim (h1 n hlo) (h2 n)

end OMA.R_oeis_a089381_R1_H2_R1_H2_R1
