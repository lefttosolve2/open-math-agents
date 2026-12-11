import OMAReductions.R_oeis_a354575_R1
import Mathlib
namespace OMA.R_oeis_a354575_R1_H1_R1

open OMA.S_oeis_a354575

def H1 : Prop := {n : ℕ | 1 ≤ n ∧ a n = n} ⊆ {1, 2, 8, 35}
def H2 : Prop := ({1, 2, 8, 35} : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ a n = n}
theorem main : H1 → H2 → OMA.R_oeis_a354575_R1.H1 := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2
end OMA.R_oeis_a354575_R1_H1_R1
