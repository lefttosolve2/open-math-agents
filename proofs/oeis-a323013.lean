import OMAStatements.S_oeis_a323013

namespace OMA.P323013
open OMA.S_oeis_a323013 Nat

lemma fin (v i j : ℕ) (h1 : fib i ≤ v) (h2 : 0 < j) (h3 : v + fib j = fib (i + 1)) :
    ∃ i j : ℕ, v < fib i ∧ (∀ i' : ℕ, v < fib i' → fib i ≤ fib i') ∧ v + fib j = fib i :=
  ⟨i + 1, j, by have := fib_pos.2 h2; omega, fun i' h => fib_mono (by
    by_contra hc
    have := fib_mono (show i' ≤ i by omega)
    omega), h3⟩

end OMA.P323013

open OMA.P323013 OMA.S_oeis_a323013 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a323013.main := by
  intro n k _ _ h
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + k ∨ n = 2 * m + 1 + k := ⟨(n - k) / 2, by omega⟩
  · refine fin _ (3 * m + 2 * k) (3 * m + 2 * k - 1 - k / 3) ?_ (by omega) ?_ <;>
      interval_cases k <;> simp [T, col, fib_add_two, mul_add, Nat.mul_add_div, add_assoc] <;> omega
  · refine fin _ (3 * m + 2 * k + 1) (3 * m + 2) ?_ (by omega) ?_ <;>
      interval_cases k <;> simp [T, col, fib_add_two, mul_add, Nat.mul_add_div, add_assoc] <;> linarith
