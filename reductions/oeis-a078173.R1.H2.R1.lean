import OMAReductions.R_oeis_a078173_R1
import Mathlib
namespace OMA.R_oeis_a078173_R1_H2_R1

open OMA.S_oeis_a078173

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → IsGreatest {s : ℕ | ∃ r t : ℕ, Sol n r s t} (2 * n)
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → IsGreatest {s : ℕ | ∃ r t : ℕ, Sol n r s t} (2 * n)
theorem main : H1 → H2 → OMA.R_oeis_a078173_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a078173_R1_H2_R1
