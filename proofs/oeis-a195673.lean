import OMAStatements.S_oeis_a195673
import Mathlib

/-!
# A195673: the difference of two shifted row polynomials is a Chebyshev polynomial

The triangle `T(p, q)` is linear in the initial values `(p, q)`, so
`T(p + 1, q + 1) - T(p, q) = T(1, 1)` entrywise, and the left-hand side is the row polynomial
`P(n) := poly 1 1 n`. It remains to identify `P(n)` with `Sₙ`:

1. Entries vanish beyond the diagonal: `T(n, k) = 0` for `k > n`.
2. Reindexing the defining recurrence gives `P(n + 2) = X · P(n + 1) - P(n)`.
3. `P(0) = 1` and `P(1) = X`, which are `S₀` and `S₁`; the Chebyshev polynomials `Sₙ` satisfy the
   same recurrence, so `P(n) = Sₙ` by two-step induction.
-/

namespace OMA.S_oeis_a195673

open Polynomial

/-- The triangle is linear in its initial values. -/
lemma T_sub (p q : ℤ) : ∀ n k, T (p + 1) (q + 1) n k - T p q n k = T 1 1 n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    match n, ih with
    | 0, _ => unfold T; split_ifs <;> ring
    | 1, _ => unfold T; split_ifs <;> ring
    | m + 2, ih =>
      have h1 := ih (m + 1) (by omega) k
      have h0 := ih m (by omega) (k - 2)
      simp only [T]
      split_ifs <;> linarith

/-- Step 1: entries beyond the diagonal vanish. -/
lemma T_eq_zero (p q : ℤ) : ∀ n k, n < k → T p q n k = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    match n, ih with
    | 0, _ => simp [T]; omega
    | 1, _ => simp [T]; omega
    | m + 2, ih =>
      simp only [T]
      rw [ih (m + 1) (by omega) k (by omega)]
      split_ifs with h
      · rw [ih m (by omega) (k - 2) (by omega)]; ring
      · ring

/-- Step 2: the row polynomials satisfy the Chebyshev recurrence. -/
lemma poly_succ_succ (p q : ℤ) (n : ℕ) :
    poly p q (n + 2) = X * poly p q (n + 1) - poly p q n := by
  unfold poly
  -- split off the two lowest-degree terms (k = n + 1, n + 2) of the top row
  have hT : ∀ k, T p q (n + 2) k = T p q (n + 1) k - (if 2 ≤ k then T p q n (k - 2) else 0) := by
    intro k; rfl
  simp only [hT, C_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_range_succ, T_eq_zero p q (n + 1) (n + 2) (by omega), C_0, zero_mul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 2 - k = (n + 1 - k) + 1 by omega, pow_succ]
    ring
  · -- the shifted part is the row polynomial two steps back: peel off k = 0 and k = 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [show ¬ (2 ≤ 0 + 1) from by omega, show ¬ (2 ≤ 0) from by omega, if_false, C_0,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_pos (by omega), show k + 1 + 1 - 2 = k by omega, show n + 2 - (k + 1 + 1) = n - k by omega]

end OMA.S_oeis_a195673

open OMA.S_oeis_a195673 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a195673.main := by
  intro p q n
  -- the difference is the row polynomial with initial values (1, 1)
  have hdiff : ∀ m, poly (p + 1) (q + 1) m - poly p q m = poly 1 1 m := by
    intro m
    unfold poly
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_mul, ← C_sub, T_sub]
  rw [hdiff]
  -- Step 3: two-step induction against the Chebyshev recurrence
  induction n using Nat.twoStepInduction with
  | zero => simp [poly, T]
  | one => simp [poly, T]
  | more m ih1 ih2 =>
    rw [poly_succ_succ, ih1, ih2]
    have := Chebyshev.S_add_two ℤ (m : ℤ)
    push_cast at this ⊢
    rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring] at this
    push_cast at this
    rw [this]
