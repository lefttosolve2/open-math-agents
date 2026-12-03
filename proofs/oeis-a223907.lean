import OMAStatements.S_oeis_a223907
import Mathlib

/-!
With |s(4,m)| = 0, 6, 11, 6, 1 (m = 0..4), a(n) = 6·2^n + 11·3^n + 6·4^n + 5^n (`hc`), which gives the
closed form after 4^n = 2^(2n). For the g.f., expand both polynomials into monomials `C c * X ^ k` and
compare coefficients: from degree 5 on this is the order-4 recurrence satisfied by the closed form.
-/

open OMA.S_oeis_a223907 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a223907.main := by
  have hc (n : ℕ) : a n = 6 * 2 ^ n + 11 * 3 ^ n + 6 * 4 ^ n + 5 ^ n := by
    simp [a, hatc, Finset.sum_range_succ, Nat.stirlingFirst]
  have ht (f : ℕ → ℤ) (c : ℤ) (k n : ℕ) :
      coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    split_ifs <;> simp [coeff_mk]
  refine ⟨fun n _ => by simp only [hc, pow_add, pow_mul]; ring, ?_⟩
  rw [show ((2 * X - 1) * (3 * X - 1) * (4 * X - 1) * (5 * X - 1) : ℤ⟦X⟧) =
      C 1 * X ^ 0 + C (-14) * X ^ 1 + C 71 * X ^ 2 + C (-154) * X ^ 3 + C 120 * X ^ 4 by
        simp only [map_one, map_ofNat, map_neg]; ring,
    show (-2 * X * (1440 * X ^ 3 - 1346 * X ^ 2 + 396 * X - 37) : ℤ⟦X⟧) =
      C 74 * X ^ 1 + C (-792) * X ^ 2 + C 2692 * X ^ 3 + C (-2880) * X ^ 4 by
        simp only [map_ofNat, map_neg]; ring]
  ext n
  simp only [A, mul_add, map_add, ht, coeff_C_mul_X_pow]
  rcases n with _ | _ | _ | _ | _ | n <;> simp [hc]
  ring
