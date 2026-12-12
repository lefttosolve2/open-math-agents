import OMAReductions.R_mo_435104_R1
import Mathlib
namespace OMA.R_mo_435104_R1_H2_R1

open OMA.S_mo_435104

def H1 : Prop := ∀ (r k : ℕ), 0 < k → k = 1 → entries (2^r-1) k = Nat.stirlingSecond (r+2) k
def H2 : Prop := ∀ (r k : ℕ), 0 < k → k ≠ 1 → entries (2^r-1) k = Nat.stirlingSecond (r+2) k
theorem main : H1 → H2 → OMA.R_mo_435104_R1.H2 := by
  intro h1 h2 r k hk
  by_cases h : k = 1
  · exact h1 r k hk h
  · exact h2 r k hk h
end OMA.R_mo_435104_R1_H2_R1
