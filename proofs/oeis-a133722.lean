import OMAStatements.S_oeis_a133722
import Mathlib


namespace OMA.P_oeis_a133722
open OMA.S_oeis_a133722 Polynomial

theorem c0 (l : ℕ) : A133713 l 0 = 1 := by
  simp [A133713]

theorem c1 (l : ℕ) : A133713 l 1 = l.choose 2 := by
  simp [A133713, Finset.sum_range_succ, Finset.prod_Icc_succ_top, coeff_mul,
    Finset.Nat.antidiagonal_succ, coeff_C_mul_X_pow, coeff_C, coeff_X_pow, coeff_one, coeff_X]

theorem c2 (l : ℕ) : A133713 l 2 = ((l.choose 2) + 1).choose 2 + l.choose 3 := by
  simp [A133713, Finset.sum_range_succ, Finset.prod_Icc_succ_top, coeff_mul,
    Finset.Nat.antidiagonal_succ, coeff_C_mul_X_pow, coeff_C, coeff_X_pow, coeff_one, coeff_X]
  ring

theorem aN3 (l : ℕ) : a (3 * l + 3) = 1 := by
  unfold a T
  rw [show (3 * l + 3 + 3 - 1) / 3 = l + 1 by omega, show 3 * (l + 1) - (3 * l + 3) = 0 by omega, c0]

theorem aN2 (l : ℕ) : a (3 * l + 2) = (l + 1).choose 2 := by
  unfold a T
  rw [show (3 * l + 2 + 3 - 1) / 3 = l + 1 by omega, show 3 * (l + 1) - (3 * l + 2) = 1 by omega, c1]

theorem aN1 (l : ℕ) : a (3 * l + 1) = ((l + 1).choose 2 + 1).choose 2 + (l + 1).choose 3 := by
  unfold a T
  rw [show (3 * l + 1 + 3 - 1) / 3 = l + 1 by omega, show 3 * (l + 1) - (3 * l + 1) = 2 by omega, c2]

theorem choose3 (n : ℕ) : (n.choose 3 : ℚ) = n * (n - 1) * (n - 2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast; ring

theorem q3 (L : ℕ) : (a (3 * L + 3) : ℚ) = 1 := by rw [aN3]; simp

theorem q2 (L : ℕ) : (a (3 * L + 2) : ℚ) = ((L : ℚ) + 1) * L / 2 := by
  rw [aN2, Nat.cast_choose_two]; push_cast; ring

theorem q1 (L : ℕ) : (a (3 * L + 1) : ℚ) =
    (((L : ℚ) + 1) * L / 2 + 1) * (((L : ℚ) + 1) * L / 2) / 2 + ((L : ℚ) + 1) * L * (L - 1) / 6 := by
  rw [aN1, Nat.cast_add, Nat.cast_choose_two, choose3, Nat.cast_add, Nat.cast_choose_two]
  push_cast; ring

theorem recQ (n : ℕ) (hn : 16 ≤ n) :
    (a n : ℚ) = 5 * a (n - 3) - 10 * a (n - 6) + 10 * a (n - 9) - 5 * a (n - 12) + a (n - 15) := by
  obtain ⟨L, r, hr, rfl⟩ : ∃ L r, r < 3 ∧ n = 3 * (L + 5) + r + 1 := ⟨(n - 1) / 3 - 5, (n - 1) % 3, by omega, by omega⟩
  interval_cases r
  · rw [show 3 * (L + 5) + 0 + 1 - 3 = 3 * (L + 4) + 1 by omega,
      show 3 * (L + 5) + 0 + 1 - 6 = 3 * (L + 3) + 1 by omega,
      show 3 * (L + 5) + 0 + 1 - 9 = 3 * (L + 2) + 1 by omega,
      show 3 * (L + 5) + 0 + 1 - 12 = 3 * (L + 1) + 1 by omega,
      show 3 * (L + 5) + 0 + 1 - 15 = 3 * L + 1 by omega,
      show 3 * (L + 5) + 0 + 1 = 3 * (L + 5) + 1 by omega]
    simp only [q1]; push_cast; ring
  · rw [show 3 * (L + 5) + 1 + 1 - 3 = 3 * (L + 4) + 2 by omega,
      show 3 * (L + 5) + 1 + 1 - 6 = 3 * (L + 3) + 2 by omega,
      show 3 * (L + 5) + 1 + 1 - 9 = 3 * (L + 2) + 2 by omega,
      show 3 * (L + 5) + 1 + 1 - 12 = 3 * (L + 1) + 2 by omega,
      show 3 * (L + 5) + 1 + 1 - 15 = 3 * L + 2 by omega,
      show 3 * (L + 5) + 1 + 1 = 3 * (L + 5) + 2 by omega]
    simp only [q2]; push_cast; ring
  · rw [show 3 * (L + 5) + 2 + 1 - 3 = 3 * (L + 4) + 3 by omega,
      show 3 * (L + 5) + 2 + 1 - 6 = 3 * (L + 3) + 3 by omega,
      show 3 * (L + 5) + 2 + 1 - 9 = 3 * (L + 2) + 3 by omega,
      show 3 * (L + 5) + 2 + 1 - 12 = 3 * (L + 1) + 3 by omega,
      show 3 * (L + 5) + 2 + 1 - 15 = 3 * L + 3 by omega,
      show 3 * (L + 5) + 2 + 1 = 3 * (L + 5) + 3 by omega]
    simp only [q3]; ring

theorem recZ (n : ℕ) (hn : 16 ≤ n) :
    (a n : ℤ) = 5 * a (n - 3) - 10 * a (n - 6) + 10 * a (n - 9) - 5 * a (n - 12) + a (n - 15) := by
  have := recQ n hn
  exact_mod_cast this

theorem tab : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 1 ∧ a 5 = 1 ∧ a 6 = 1 ∧ a 7 = 7 ∧ a 8 = 3 ∧
    a 9 = 1 ∧ a 10 = 25 ∧ a 11 = 6 ∧ a 12 = 1 ∧ a 13 = 65 ∧ a 14 = 10 ∧ a 15 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (aN1 0).trans (by decide)
  · exact (aN2 0).trans (by decide)
  · exact (aN3 0)
  · exact (aN1 1).trans (by decide)
  · exact (aN2 1).trans (by decide)
  · exact (aN3 1)
  · exact (aN1 2).trans (by decide)
  · exact (aN2 2).trans (by decide)
  · exact (aN3 2)
  · exact (aN1 3).trans (by decide)
  · exact (aN2 3).trans (by decide)
  · exact (aN3 3)
  · exact (aN1 4).trans (by decide)
  · exact (aN2 4).trans (by decide)
  · exact (aN3 4)


end OMA.P_oeis_a133722

namespace OMA.P_oeis_a133722
open OMA.S_oeis_a133722 PowerSeries

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 5 * (1 + X + X ^ 2) ^ 5) =
      (X ^ 3 * (1 + X + X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5 + 6 * X ^ 6 + X ^ 8 - 4 * X ^ 9 +
        X ^ 12) : ℤ⟦X⟧) := by
  have hD : ((1 : ℤ⟦X⟧) - X) ^ 5 * (1 + X + X ^ 2) ^ 5 =
      1 - 5 * X ^ 3 + 10 * X ^ 6 - 10 * X ^ 9 + 5 * X ^ 12 - X ^ 15 := by ring
  have hR : (X ^ 3 * (1 + X + X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5 + 6 * X ^ 6 + X ^ 8 -
      4 * X ^ 9 + X ^ 12) : ℤ⟦X⟧) =
      C 1 * X ^ 3 + C 1 * X ^ 4 + C 1 * X ^ 5 + C (-4) * X ^ 6 + C 2 * X ^ 7 + C (-2) * X ^ 8 +
        C 6 * X ^ 9 + C 1 * X ^ 11 + C (-4) * X ^ 12 + C 1 * X ^ 15 := by
    simp only [map_one, map_neg, map_ofNat]; ring
  have hL : ((1 : ℤ⟦X⟧) - 5 * X ^ 3 + 10 * X ^ 6 - 10 * X ^ 9 + 5 * X ^ 12 - X ^ 15) =
      C 1 * X ^ 0 + C (-5) * X ^ 3 + C 10 * X ^ 6 + C (-10) * X ^ 9 + C 5 * X ^ 12 +
        C (-1) * X ^ 15 := by
    simp only [map_one, map_neg, map_ofNat]; ring
  rw [hD, hR, hL]
  ext n
  simp only [map_add, coeff_C_mul_X_pow]
  simp only [mul_add, map_add, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge 15 n with hn | hn
  · have h := recZ n (by omega)
    simp only [show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega,
      show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 15 by omega, if_false,
      show n - 0 ≠ 0 by omega, show n - 3 ≠ 0 by omega, show n - 6 ≠ 0 by omega,
      show n - 9 ≠ 0 by omega, show n - 12 ≠ 0 by omega, show n - 15 ≠ 0 by omega,
      show 0 ≤ n by omega, show 3 ≤ n by omega, show 6 ≤ n by omega, show 9 ≤ n by omega,
      show 12 ≤ n by omega, show 15 ≤ n by omega, if_true, Nat.sub_zero]
    rw [if_neg (by omega)]
    linarith
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15⟩ := tab
    interval_cases n <;> simp [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]

end OMA.P_oeis_a133722

theorem OMA.solution : type_of% @OMA.S_oeis_a133722.main :=
  ⟨OMA.P_oeis_a133722.recZ, OMA.P_oeis_a133722.gf⟩
