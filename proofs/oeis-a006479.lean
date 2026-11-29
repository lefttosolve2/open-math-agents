import OMAStatements.S_oeis_a006479
import Mathlib

namespace OMA.S_oeis_a006479

def rhs (n : ℕ) : ℤ := -3 - 2 * (u (n + 2) : ℤ) - 3 * (u (n + 1) : ℤ) + 2 * (v n : ℤ) + (Nat.fib (n + 5) : ℤ)

theorem rhs_rec (n : ℕ) : rhs (n+7) = 4*rhs (n+6)-3*rhs (n+5)-5*rhs (n+4)+5*rhs (n+3)+3*rhs (n+2)-2*rhs (n+1)-rhs n := by
  simp only [rhs, u, v, Nat.fib_add, Nat.cast_add, Nat.cast_mul]
  norm_num [Nat.fib] <;> ring


theorem a_eq_rhs (n : ℕ) : a n = rhs n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 7
    · interval_cases n <;> norm_num [a, rhs, u, v, Nat.fib]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n-7, by omega⟩
      rw [a, rhs_rec]
      rw [ih (m+6) (by omega), ih (m+5) (by omega), ih (m+4) (by omega), ih (m+3) (by omega), ih (m+2) (by omega), ih (m+1) (by omega), ih m (by omega)]

end OMA.S_oeis_a006479

theorem OMA.solution : type_of% @OMA.S_oeis_a006479.main := by
  intro n
  exact OMA.S_oeis_a006479.a_eq_rhs n