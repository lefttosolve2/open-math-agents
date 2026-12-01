import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2
import Mathlib

/-!
# Step `H1` of the reduction `Erdos396.erdos_396.R2.H2.R2.H2.R3.H3.R2.H3.R2`

An upper-half base-`p` digit at place `j - 1` (`p <= 2 * (n / p ^ (j - 1) % p)`) gives a
carry at place `j`. Write `j = s + 1`: by `Nat.mod_pow_succ`,
`n % p ^ (s + 1) = n % p ^ s + p ^ s * (n / p ^ s % p)`, and the digit bound multiplies
through by `p ^ s`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2.H1 := by
  intro n p j hp hj h
  obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  rw [Nat.mod_pow_succ, pow_succ]
  have h1 : p ^ s * p ≤ p ^ s * (2 * (n / p ^ s % p)) := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le (n % p ^ s)]
