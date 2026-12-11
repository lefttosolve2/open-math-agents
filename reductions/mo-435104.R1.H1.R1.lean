import OMAReductions.R_mo_435104_R1
import Mathlib
namespace OMA.R_mo_435104_R1_H1_R1

open OMA.S_mo_435104

def H1 : Prop := ∀ (n k : ℕ), 0 < k → k = 1 → entries n k = ((k*H n k + H n (k-1) : ℕ) : ℚ)
def H2 : Prop := ∀ (n k : ℕ), 0 < k → k ≠ 1 → entries n k = ((k*H n k + H n (k-1) : ℕ) : ℚ)
theorem main : H1 → H2 → OMA.R_mo_435104_R1.H1 := by
  intro h1 h2 n k hk
  by_cases h : k = 1
  · exact h1 n k hk h
  · exact h2 n k hk h
end OMA.R_mo_435104_R1_H1_R1
