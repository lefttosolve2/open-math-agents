import OMAStatements.S_arxiv_2501_00716
import Mathlib

namespace A2501
open Polynomial OMA.S_arxiv_2501_00716

theorem e (p : ℤ[X]) :
    (X ^ 2 * (X - 1) * derivative p : ℤ[X]) = X ^ 3 * derivative p - X ^ 2 * derivative p := by
  ring

theorem hc (p : ℤ[X]) (m : ℕ) :
    (X ^ 2 * (X - 1) * derivative p).coeff (m + 3) =
      ((m : ℤ) + 1) * p.coeff (m + 1) - ((m : ℤ) + 2) * p.coeff (m + 1 + 1) := by
  rw [e, coeff_sub, coeff_X_pow_mul, show m + 3 = m + 1 + 2 by omega, coeff_X_pow_mul,
    coeff_derivative, coeff_derivative]
  push_cast; ring

theorem hc2 (p : ℤ[X]) : (X ^ 2 * (X - 1) * derivative p).coeff 2 = -p.coeff 1 := by
  rw [e, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul', coeff_derivative]; simp

theorem hc1 (p : ℤ[X]) : (X ^ 2 * (X - 1) * derivative p).coeff 1 = 0 := by
  rw [e, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']; simp

theorem hc0 (p : ℤ[X]) : (X ^ 2 * (X - 1) * derivative p).coeff 0 = 0 := by
  rw [e, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']; simp

theorem hs (n : ℕ) : hxi (n + 1) = X ^ 2 * (X - 1) * derivative (hxi n) := rfl

theorem small (p : ℤ[X]) (k : ℕ) (hk : k < 3) :
    (X ^ 2 * (X - 1) * derivative p).coeff k = if k = 2 then -p.coeff 1 else 0 := by
  interval_cases k
  · simp [hc0]
  · simp [hc1]
  · simp [hc2]

theorem main' : ∀ j : ℕ,
    (∀ k, 2 * j + 3 < k → (hxi (j + 1)).coeff k = 0) ∧
    (hxi (j + 1)).coeff (2 * j + 3) = ((2 * j + 1).doubleFactorial : ℤ) ∧
    3 * (hxi (j + 1)).coeff (2 * j + 2) = -((2 * j + 3).doubleFactorial : ℤ) ∧
    (hxi (j + 1)).coeff (j + 2) = (-1) ^ (j + 1) * ((j + 1).factorial : ℤ) ∧
    (∀ k ≤ j + 1, (hxi (j + 1)).coeff k = 0) := by
  intro j
  induction j with
  | zero =>
    have hp : ∀ k, (hxi 0).coeff k = if k = 0 then -1 else if k = 1 then 1 else 0 := by
      intro k
      simp only [hxi, coeff_sub, coeff_X, coeff_one]
      rcases k with _ | _ | k <;> simp
    refine ⟨fun k hk => ?_, ?_, ?_, ?_, fun k hk => ?_⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k by omega)
      rw [hs, hc, hp, hp]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    · rw [hs, hc, hp, hp]; simp
    · rw [hs, hc2, hp]; simp
    · rw [hs, hc2, hp]; simp
    · rw [hs, small _ k (by omega), hp]
      rw [if_neg (by omega)]
  | succ j ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨fun k hk => ?_, ?_, ?_, ?_, fun k hk => ?_⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k by omega)
      rw [hs, hc, i1 _ (by omega), i1 _ (by omega)]; ring
    · rw [show 2 * (j + 1) + 3 = (2 * j + 2) + 3 by omega, hs, hc,
        show 2 * j + 2 + 1 = 2 * j + 3 by omega, i2, i1 _ (by omega),
        show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, Nat.doubleFactorial_add_two]
      push_cast; ring
    · rw [show 2 * (j + 1) + 2 = (2 * j + 1) + 3 by omega, hs, hc,
        show 2 * j + 1 + 1 = 2 * j + 2 by omega, show 2 * j + 2 + 1 = 2 * j + 3 by omega, i2,
        show 2 * (j + 1) + 3 = (2 * j + 3) + 2 by omega, Nat.doubleFactorial_add_two]
      have hd : ((2 * j + 3).doubleFactorial : ℤ) = (2 * j + 3 : ℤ) * (2 * j + 1).doubleFactorial := by
        rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega, Nat.doubleFactorial_add_two]; push_cast; ring
      push_cast
      linear_combination (2 * (j : ℤ) + 2) * i3 + 3 * hd
    · rw [show j + 1 + 2 = j + 3 by omega, hs, hc, i5 _ (by omega),
        show j + 1 + 1 = j + 2 by omega, i4, Nat.factorial_succ (j + 1)]
      push_cast; ring
    · rcases Nat.lt_or_ge k 3 with h3 | h3
      · rw [hs, small _ k h3, i5 1 (by omega)]; simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h3
        rw [hs, hc, i5 _ (by omega), i5 _ (by omega)]; ring

end A2501

open A2501 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716.main := by
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨i1, i2, i3, i4, i5⟩ := main' j
  refine ⟨?_, ?_, ?_, ?_, i5, fun h2 => ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      exact i1 k (by omega)
    · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega, i2]
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega, i2, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  · rw [show 2 * (j + 1) = 2 * j + 2 by omega, i3, show 2 * j + 2 + 1 = 2 * j + 3 by omega]
  · exact i4
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    obtain ⟨-, -, -, k4, -⟩ := main' i
    rw [show i + 1 + 1 + 2 = (i + 1) + 3 by omega, hs, hc, show i + 1 + 1 = i + 2 by omega, k4,
      show i + 1 + 1 - 1 = i + 1 by omega, show i + 1 + 1 + 1 = i + 1 + 1 + 1 from rfl,
      Nat.factorial_succ (i + 1)]
    push_cast; ring
