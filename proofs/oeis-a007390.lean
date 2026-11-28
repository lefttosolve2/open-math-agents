import OMAStatements.S_oeis_a007390
import Mathlib

/-!
# A007390: recurrence and generating function

`a(n) = L(n) - b(n)` where `L` is the Lucas sequence and `b(n)` is `3` for even and `n + 1` for odd
`n ≥ 2`. The operator `(1 - X)²(1 + X)²(1 - X - X²) = (1 - X - X²)(1 - X²)²` has coefficients
`1, -1, -3, 2, 3, -1, -1`.

1. `L(m + 2) = L(m + 1) + L(m)`, so `1 - X - X²` (and hence the whole operator) annihilates `L`.
2. For `m ≥ 2`, `b(m + 4) = 2 b(m + 2) - b(m)`, so `(1 - X²)²` annihilates `b` from index `6` on, and the
   whole operator annihilates it from index `8` on.
3. Hence the recurrence holds for `n > 7`. The generating-function identity is the same statement
   read coefficientwise: coefficients `8, 9, …` vanish by step 3 and those of `X⁰, …, X⁷` are checked
   directly.
-/

namespace OMA.S_oeis_a007390

/-- Step 1: the Lucas recurrence. -/
lemma lucas_step (m : ℕ) : lucas (m + 2) = lucas (m + 1) + lucas m := by
  unfold lucas
  have h1 : (Nat.fib (m + 2) : ℤ) = Nat.fib m + Nat.fib (m + 1) := by exact_mod_cast Nat.fib_add_two
  have h2 : (Nat.fib (m + 3) : ℤ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
    exact_mod_cast (Nat.fib_add_two (n := m + 1))
  rw [show m + 2 + 1 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring]
  linarith

/-- Step 2: `b` has vanishing second difference in steps of two from index `2` on. -/
lemma b_step (m : ℕ) (hm : 2 ≤ m) : b (m + 4) = 2 * b (m + 2) - b m := by
  have key : ∀ j, 2 ≤ j → b j = if j % 2 = 0 then 3 else (j : ℤ) + 1 := by
    intro j hj; unfold b; rw [if_neg (by omega), if_neg (by omega)]
  rw [key (m + 4) (by omega), key (m + 2) (by omega), key m hm]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [if_pos (by omega), if_pos (by omega), if_pos h]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; push_cast; ring

/-- Step 3: the recurrence in shifted form. -/
lemma rec_shift (k : ℕ) : a (k + 8) =
    a (k + 7) + 3 * a (k + 6) - 2 * a (k + 5) - 3 * a (k + 4) + a (k + 3) + a (k + 2) := by
  have l6 := lucas_step (k + 6); have l5 := lucas_step (k + 5); have l4 := lucas_step (k + 4)
  have l3 := lucas_step (k + 3); have l2 := lucas_step (k + 2)
  have b4 := b_step (k + 4) (by omega); have b3 := b_step (k + 3) (by omega)
  have b2 := b_step (k + 2) (by omega)
  unfold a
  linarith

end OMA.S_oeis_a007390

open OMA.S_oeis_a007390 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a007390.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · have el : ∀ S : PowerSeries ℤ, (1 - X) ^ 2 * (1 + X) ^ 2 * (1 - X - X ^ 2) * S =
        C 1 * (S * X ^ 0) + C (-1) * (S * X ^ 1) + C (-3) * (S * X ^ 2) + C 2 * (S * X ^ 3) +
          C 3 * (S * X ^ 4) + C (-1) * (S * X ^ 5) + C (-1) * (S * X ^ 6) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (X ^ 4 * (4 + X - 2 * X ^ 2 - X ^ 3) : PowerSeries ℤ) =
        X ^ 4 * C 4 + X ^ 5 * C 1 + X ^ 6 * C (-2) + X ^ 7 * C (-1) := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
    by_cases hn : n < 8
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
      have h := rec_shift k
      simp
      linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    exact rec_shift k
