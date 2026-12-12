import OMAReductions.R_mo_388967_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_mo_388967_R1_H2_R1

open OMA.S_mo_388967

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → ∀ m ∈ {d : ℕ | ∃ A : ℕ → Sq n, Admissible n A ∧ Module.finrank ℂ (Submodule.span ℂ (Set.range A)) = d}, (2 * n - 1) ≤ m
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → ∀ m ∈ {d : ℕ | ∃ A : ℕ → Sq n, Admissible n A ∧ Module.finrank ℂ (Submodule.span ℂ (Set.range A)) = d}, (2 * n - 1) ≤ m
theorem main : H1 → H2 → OMA.R_mo_388967_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 1
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_mo_388967_R1_H2_R1
