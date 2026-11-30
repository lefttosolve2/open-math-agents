import OMAStatements.S_mo_131833
import Mathlib

namespace OMA.P131833

open Polynomial

theorem nsq (n k : ℕ) (hk : 1 < k) (h : k * k ∣ n) : ¬ Squarefree n := fun hs => by
  have := Nat.isUnit_iff.mp (hs k h)
  omega

theorem c3 : 4 * cyclotomic 3 ℤ = (1 + 2 * X ^ 1 : Polynomial ℤ) ^ 2 - (-1) ^ ((3 - 1) / 2) * ((3 : ℕ) : Polynomial ℤ) * ((-1) : Polynomial ℤ) ^ 2 := by
  haveI := Fact.mk (show Nat.Prime 3 by norm_num)
  rw [cyclotomic_prime ℤ 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (3 - 1) / 2 = 1 from rfl, Nat.cast_ofNat]
  ring

theorem c5 : 4 * cyclotomic 5 ℤ = (2 + 1 * X ^ 1 + 2 * X ^ 2 : Polynomial ℤ) ^ 2 - (-1) ^ ((5 - 1) / 2) * ((5 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 : Polynomial ℤ) ^ 2 := by
  haveI := Fact.mk (show Nat.Prime 5 by norm_num)
  rw [cyclotomic_prime ℤ 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (5 - 1) / 2 = 2 from rfl, Nat.cast_ofNat]
  ring

theorem c7 : 4 * cyclotomic 7 ℤ = ((-2) + (-1) * X ^ 1 + 1 * X ^ 2 + 2 * X ^ 3 : Polynomial ℤ) ^ 2 - (-1) ^ ((7 - 1) / 2) * ((7 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 + (-1) * X ^ 2 : Polynomial ℤ) ^ 2 := by
  haveI := Fact.mk (show Nat.Prime 7 by norm_num)
  rw [cyclotomic_prime ℤ 7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (7 - 1) / 2 = 3 from rfl, Nat.cast_ofNat]
  ring

theorem c11 : 4 * cyclotomic 11 ℤ = ((-2) + (-1) * X ^ 1 + 2 * X ^ 2 + (-2) * X ^ 3 + 1 * X ^ 4 + 2 * X ^ 5 : Polynomial ℤ) ^ 2 - (-1) ^ ((11 - 1) / 2) * ((11 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 + (-1) * X ^ 4 : Polynomial ℤ) ^ 2 := by
  haveI := Fact.mk (show Nat.Prime 11 by norm_num)
  rw [cyclotomic_prime ℤ 11]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (11 - 1) / 2 = 5 from rfl, Nat.cast_ofNat]
  ring

theorem c13 : 4 * cyclotomic 13 ℤ = (2 + 1 * X ^ 1 + 4 * X ^ 2 + (-1) * X ^ 3 + 4 * X ^ 4 + 1 * X ^ 5 + 2 * X ^ 6 : Polynomial ℤ) ^ 2 - (-1) ^ ((13 - 1) / 2) * ((13 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 + (-1) * X ^ 3 + (-1) * X ^ 5 : Polynomial ℤ) ^ 2 := by
  haveI := Fact.mk (show Nat.Prime 13 by norm_num)
  rw [cyclotomic_prime ℤ 13]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (13 - 1) / 2 = 6 from rfl, Nat.cast_ofNat]
  ring

theorem cyc15 : cyclotomic 15 ℤ = (1 + (-1) * X ^ 1 + 1 * X ^ 3 + (-1) * X ^ 4 + 1 * X ^ 5 + (-1) * X ^ 7 + 1 * X ^ 8 : Polynomial ℤ) := by
  haveI := Fact.mk (show Nat.Prime 5 by norm_num)
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 3) (n := 5) (by norm_num) (by norm_num) ℤ
  rw [show 5 * 3 = 15 from rfl] at h
  apply mul_right_cancel₀ (cyclotomic_ne_zero 5 ℤ)
  rw [← h, cyclotomic_prime ℤ 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_pow, expand_X, map_zero, zero_add, map_one, pow_zero]
  ring

theorem c15 : 4 * cyclotomic 15 ℤ = (2 + (-1) * X ^ 1 + (-4) * X ^ 2 + (-1) * X ^ 3 + 2 * X ^ 4 : Polynomial ℤ) ^ 2 - (-1) ^ ((15 - 1) / 2) * ((15 : ℕ) : Polynomial ℤ) * (1 * X ^ 1 + (-1) * X ^ 3 : Polynomial ℤ) ^ 2 := by
  rw [cyc15]
  rw [show (15 - 1) / 2 = 7 from rfl, Nat.cast_ofNat]
  ring

theorem c17 : 4 * cyclotomic 17 ℤ = (2 + 1 * X ^ 1 + 5 * X ^ 2 + 7 * X ^ 3 + 4 * X ^ 4 + 7 * X ^ 5 + 5 * X ^ 6 + 1 * X ^ 7 + 2 * X ^ 8 : Polynomial ℤ) ^ 2 - (-1) ^ ((17 - 1) / 2) * ((17 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 + (-1) * X ^ 2 + (-1) * X ^ 3 + (-2) * X ^ 4 + (-1) * X ^ 5 + (-1) * X ^ 6 + (-1) * X ^ 7 : Polynomial ℤ) ^ 2 := by
  haveI := Fact.mk (show Nat.Prime 17 by norm_num)
  rw [cyclotomic_prime ℤ 17]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (17 - 1) / 2 = 8 from rfl, Nat.cast_ofNat]
  ring

theorem c19 : 4 * cyclotomic 19 ℤ = ((-2) + (-1) * X ^ 1 + 4 * X ^ 2 + (-3) * X ^ 3 + (-5) * X ^ 4 + 5 * X ^ 5 + 3 * X ^ 6 + (-4) * X ^ 7 + 1 * X ^ 8 + 2 * X ^ 9 : Polynomial ℤ) ^ 2 - (-1) ^ ((19 - 1) / 2) * ((19 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 + 1 * X ^ 3 + (-1) * X ^ 4 + (-1) * X ^ 5 + 1 * X ^ 6 + (-1) * X ^ 8 : Polynomial ℤ) ^ 2 := by
  haveI := Fact.mk (show Nat.Prime 19 by norm_num)
  rw [cyclotomic_prime ℤ 19]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (19 - 1) / 2 = 9 from rfl, Nat.cast_ofNat]
  ring

theorem cyc21 : cyclotomic 21 ℤ = (1 + (-1) * X ^ 1 + 1 * X ^ 3 + (-1) * X ^ 4 + 1 * X ^ 6 + (-1) * X ^ 8 + 1 * X ^ 9 + (-1) * X ^ 11 + 1 * X ^ 12 : Polynomial ℤ) := by
  haveI := Fact.mk (show Nat.Prime 7 by norm_num)
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 3) (n := 7) (by norm_num) (by norm_num) ℤ
  rw [show 7 * 3 = 21 from rfl] at h
  apply mul_right_cancel₀ (cyclotomic_ne_zero 7 ℤ)
  rw [← h, cyclotomic_prime ℤ 7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_pow, expand_X, map_zero, zero_add, map_one, pow_zero]
  ring

theorem c21 : 4 * cyclotomic 21 ℤ = (2 + (-1) * X ^ 1 + 5 * X ^ 2 + (-7) * X ^ 3 + 5 * X ^ 4 + (-1) * X ^ 5 + 2 * X ^ 6 : Polynomial ℤ) ^ 2 - (-1) ^ ((21 - 1) / 2) * ((21 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 + 1 * X ^ 2 + (-1) * X ^ 3 + 1 * X ^ 4 + (-1) * X ^ 5 : Polynomial ℤ) ^ 2 := by
  rw [cyc21]
  rw [show (21 - 1) / 2 = 10 from rfl, Nat.cast_ofNat]
  ring

theorem c23 : 4 * cyclotomic 23 ℤ = ((-2) + (-1) * X ^ 1 + 5 * X ^ 2 + 8 * X ^ 3 + 7 * X ^ 4 + 4 * X ^ 5 + (-4) * X ^ 6 + (-7) * X ^ 7 + (-8) * X ^ 8 + (-5) * X ^ 9 + 1 * X ^ 10 + 2 * X ^ 11 : Polynomial ℤ) ^ 2 - (-1) ^ ((23 - 1) / 2) * ((23 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 + (-1) * X ^ 2 + 1 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + 1 * X ^ 7 + (-1) * X ^ 9 + (-1) * X ^ 10 : Polynomial ℤ) ^ 2 := by
  haveI := Fact.mk (show Nat.Prime 23 by norm_num)
  rw [cyclotomic_prime ℤ 23]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (23 - 1) / 2 = 11 from rfl, Nat.cast_ofNat]
  ring

theorem c29 : 4 * cyclotomic 29 ℤ = (2 + 1 * X ^ 1 + 8 * X ^ 2 + (-3) * X ^ 3 + 1 * X ^ 4 + (-2) * X ^ 5 + 3 * X ^ 6 + 9 * X ^ 7 + 3 * X ^ 8 + (-2) * X ^ 9 + 1 * X ^ 10 + (-3) * X ^ 11 + 8 * X ^ 12 + 1 * X ^ 13 + 2 * X ^ 14 : Polynomial ℤ) ^ 2 - (-1) ^ ((29 - 1) / 2) * ((29 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 + (-1) * X ^ 3 + 1 * X ^ 4 + (-1) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 8 + 1 * X ^ 10 + (-1) * X ^ 11 + (-1) * X ^ 13 : Polynomial ℤ) ^ 2 := by
  haveI := Fact.mk (show Nat.Prime 29 by norm_num)
  rw [cyclotomic_prime ℤ 29]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (29 - 1) / 2 = 14 from rfl, Nat.cast_ofNat]
  ring

theorem c31 : 4 * cyclotomic 31 ℤ = ((-2) + (-1) * X ^ 1 + 7 * X ^ 2 + 11 * X ^ 3 + (-2) * X ^ 4 + (-8) * X ^ 5 + 3 * X ^ 6 + 5 * X ^ 7 + (-5) * X ^ 8 + (-3) * X ^ 9 + 8 * X ^ 10 + 2 * X ^ 11 + (-11) * X ^ 12 + (-7) * X ^ 13 + 1 * X ^ 14 + 2 * X ^ 15 : Polynomial ℤ) ^ 2 - (-1) ^ ((31 - 1) / 2) * ((31 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 + (-1) * X ^ 2 + 1 * X ^ 3 + 2 * X ^ 4 + (-1) * X ^ 6 + 1 * X ^ 7 + 1 * X ^ 8 + (-1) * X ^ 9 + 2 * X ^ 11 + 1 * X ^ 12 + (-1) * X ^ 13 + (-1) * X ^ 14 : Polynomial ℤ) ^ 2 := by
  haveI := Fact.mk (show Nat.Prime 31 by norm_num)
  rw [cyclotomic_prime ℤ 31]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (31 - 1) / 2 = 15 from rfl, Nat.cast_ofNat]
  ring

theorem cyc33 : cyclotomic 33 ℤ = (1 + (-1) * X ^ 1 + 1 * X ^ 3 + (-1) * X ^ 4 + 1 * X ^ 6 + (-1) * X ^ 7 + 1 * X ^ 9 + (-1) * X ^ 10 + 1 * X ^ 11 + (-1) * X ^ 13 + 1 * X ^ 14 + (-1) * X ^ 16 + 1 * X ^ 17 + (-1) * X ^ 19 + 1 * X ^ 20 : Polynomial ℤ) := by
  haveI := Fact.mk (show Nat.Prime 11 by norm_num)
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 3) (n := 11) (by norm_num) (by norm_num) ℤ
  rw [show 11 * 3 = 33 from rfl] at h
  apply mul_right_cancel₀ (cyclotomic_ne_zero 11 ℤ)
  rw [← h, cyclotomic_prime ℤ 11]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_pow, expand_X, map_zero, zero_add, map_one, pow_zero]
  ring

theorem c33 : 4 * cyclotomic 33 ℤ = (2 + (-1) * X ^ 1 + 8 * X ^ 2 + 5 * X ^ 3 + 2 * X ^ 4 + 14 * X ^ 5 + 2 * X ^ 6 + 5 * X ^ 7 + 8 * X ^ 8 + (-1) * X ^ 9 + 2 * X ^ 10 : Polynomial ℤ) ^ 2 - (-1) ^ ((33 - 1) / 2) * ((33 : ℕ) : Polynomial ℤ) * ((-1) * X ^ 1 + (-1) * X ^ 3 + (-2) * X ^ 4 + (-2) * X ^ 6 + (-1) * X ^ 7 + (-1) * X ^ 9 : Polynomial ℤ) ^ 2 := by
  rw [cyc33]
  rw [show (33 - 1) / 2 = 16 from rfl, Nat.cast_ofNat]
  ring

theorem cyc35 : cyclotomic 35 ℤ = (1 + (-1) * X ^ 1 + 1 * X ^ 5 + (-1) * X ^ 6 + 1 * X ^ 7 + (-1) * X ^ 8 + 1 * X ^ 10 + (-1) * X ^ 11 + 1 * X ^ 12 + (-1) * X ^ 13 + 1 * X ^ 14 + (-1) * X ^ 16 + 1 * X ^ 17 + (-1) * X ^ 18 + 1 * X ^ 19 + (-1) * X ^ 23 + 1 * X ^ 24 : Polynomial ℤ) := by
  haveI := Fact.mk (show Nat.Prime 7 by norm_num)
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 5) (n := 7) (by norm_num) (by norm_num) ℤ
  rw [show 7 * 5 = 35 from rfl] at h
  apply mul_right_cancel₀ (cyclotomic_ne_zero 7 ℤ)
  rw [← h, cyclotomic_prime ℤ 7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_pow, expand_X, map_zero, zero_add, map_one, pow_zero]
  ring

theorem c35 : 4 * cyclotomic 35 ℤ = (2 + (-1) * X ^ 1 + (-9) * X ^ 2 + 13 * X ^ 3 + (-5) * X ^ 4 + (-13) * X ^ 5 + 24 * X ^ 6 + (-13) * X ^ 7 + (-5) * X ^ 8 + 13 * X ^ 9 + (-9) * X ^ 10 + (-1) * X ^ 11 + 2 * X ^ 12 : Polynomial ℤ) ^ 2 - (-1) ^ ((35 - 1) / 2) * ((35 : ℕ) : Polynomial ℤ) * (1 * X ^ 1 + (-1) * X ^ 2 + (-1) * X ^ 3 + 3 * X ^ 4 + (-3) * X ^ 5 + 3 * X ^ 7 + (-3) * X ^ 8 + 1 * X ^ 9 + 1 * X ^ 10 + (-1) * X ^ 11 : Polynomial ℤ) ^ 2 := by
  rw [cyc35]
  rw [show (35 - 1) / 2 = 17 from rfl, Nat.cast_ofNat]
  ring

end OMA.P131833

open OMA.P131833 in
theorem OMA.solution : type_of% @OMA.S_mo_131833.main := by
  intro n hn hodd hsq
  rw [Finset.mem_Icc] at hn
  rw [Nat.odd_iff] at hodd
  obtain ⟨h1, h2⟩ := hn
  interval_cases n
  all_goals first
    | (exfalso; revert hodd; decide)
    | (exfalso; refine nsq _ 3 ?_ ?_ hsq <;> decide)
    | (exfalso; refine nsq _ 5 ?_ ?_ hsq <;> decide)
    | exact ⟨_, _, c3⟩
    | exact ⟨_, _, c5⟩
    | exact ⟨_, _, c7⟩
    | exact ⟨_, _, c11⟩
    | exact ⟨_, _, c13⟩
    | exact ⟨_, _, c15⟩
    | exact ⟨_, _, c17⟩
    | exact ⟨_, _, c19⟩
    | exact ⟨_, _, c21⟩
    | exact ⟨_, _, c23⟩
    | exact ⟨_, _, c29⟩
    | exact ⟨_, _, c31⟩
    | exact ⟨_, _, c33⟩
    | exact ⟨_, _, c35⟩
