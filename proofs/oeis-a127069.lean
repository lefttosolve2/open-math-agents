import OMAStatements.S_oeis_a127069
import Mathlib

namespace OMA.S_oeis_a127069

private lemma closed (k : ℕ) : a (k + 1) = (2 ^ k + 1) * (2 ^ (k + 1) + 1) := by
  unfold a
  rw [Nat.add_sub_cancel]
  have hpos : 0 < 2 ^ 2 ^ k - 1 := by
    have : 2 ^ 1 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    omega
  apply Nat.div_eq_of_eq_mul_left hpos
  generalize 2 ^ 2 ^ k - 1 = A
  ring

private lemma closedZ (k : ℕ) : (a (k + 1) : ℤ) = (2 ^ k + 1) * (2 ^ (k + 1) + 1) := by
  rw [closed]
  push_cast
  ring

end OMA.S_oeis_a127069

open OMA.S_oeis_a127069 in
theorem OMA.solution : type_of% @OMA.S_oeis_a127069.main := by
  have a2 : a 2 = 15 := by decide
  have a3 : a 3 = 45 := by decide
  have a4 : a 4 = 153 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have hL : ∀ S : PowerSeries ℤ,
        S * ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X)) =
          S - 7 • (S * PowerSeries.X ^ 1) + 14 • (S * PowerSeries.X ^ 2)
            - 8 • (S * PowerSeries.X ^ 3) := by
      intro S
      simp only [nsmul_eq_mul]
      push_cast
      ring
    have hR : (3 * PowerSeries.X ^ 2 * (5 - 20 * PowerSeries.X + 16 * PowerSeries.X ^ 2) :
        PowerSeries ℤ) =
          15 • PowerSeries.X ^ 2 - 60 • PowerSeries.X ^ 3 + 48 • PowerSeries.X ^ 4 := by
      simp only [nsmul_eq_mul]
      push_cast
      ring
    rw [hL, hR]
    ext n
    simp only [map_sub, map_add, map_nsmul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow]
    by_cases hn : n < 5
    · interval_cases n <;> simp [a2, a3, a4]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      rw [show k + 5 - 1 = k + 4 from rfl, show k + 5 - 2 = k + 3 from rfl,
        show k + 5 - 3 = k + 2 from rfl]
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
      rw [closedZ (k + 4), closedZ (k + 3), closedZ (k + 2), closedZ (k + 1)]
      simp only [nsmul_eq_mul, smul_zero]
      push_cast
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    rw [show k + 5 - 1 = k + 4 from rfl, show k + 5 - 2 = k + 3 from rfl,
      show k + 5 - 3 = k + 2 from rfl]
    rw [closedZ (k + 4), closedZ (k + 3), closedZ (k + 2), closedZ (k + 1)]
    ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [closed]
    symm
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have h4 : (4 : ℕ) ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, Nat.mul_pow]
    rw [h4, pow_succ]
    ring
