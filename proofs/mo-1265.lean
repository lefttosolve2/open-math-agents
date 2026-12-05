import OMAStatements.S_mo_1265
import Mathlib
open OMA.S_mo_1265
namespace OMAAux_S_mo_1265

theorem main_aux : ∀ k : ℕ, 1 ≤ k → ¬ ∃ m : ℕ, 2 * k * (2 * k + 3) = m ^ 2  := by
  rintro k hk ⟨m, hm⟩
  have h1 : (2 * k + 1) ^ 2 < m ^ 2 := by
    rw [← hm]
    nlinarith
  have h2 : m ^ 2 < (2 * k + 2) ^ 2 := by
    rw [← hm]
    nlinarith
  have a := (Nat.pow_lt_pow_iff_left (two_ne_zero)).mp h1
  have b := (Nat.pow_lt_pow_iff_left (two_ne_zero)).mp h2
  omega
end OMAAux_S_mo_1265

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by exact @OMAAux_S_mo_1265.main_aux
