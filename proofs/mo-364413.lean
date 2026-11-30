import OMAStatements.S_mo_364413
import Mathlib

private theorem divides_exponent {q r p k : ℕ} (hpdiv : p ∣ primorial q)
    (h : r ^ k ≡ 1 [MOD primorial q]) : orderOf (r : ZMod p) ∣ k := by
  have hm : r ^ k ≡ 1 [MOD p] := Nat.ModEq.of_dvd hpdiv h
  have hz : (r : ZMod p) ^ k = 1 := by
    have hz' : ((r^k : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff (r^k) 1 p).mpr hm
    simpa only [Nat.cast_pow, Nat.cast_one] using hz'
  exact orderOf_dvd_of_pow_eq_one hz

set_option maxRecDepth 16384 in
private theorem pow_2_1 : (3 : ZMod 2) ^ 1 = (1 : ZMod 2) := by decide
set_option maxRecDepth 16384 in
private theorem member_2 : 3 ^ 1 ≡ 1 [MOD primorial 2] := by
  have hpm : primorial 2 = 2 := by decide
  rw [hpm]
  apply (ZMod.natCast_eq_natCast_iff (3^1) 1 2).mp
  rw [Nat.cast_pow]
  exact pow_2_1

private theorem least_2 :
    IsLeast {k : ℕ | 0 < k ∧ 3 ^ k ≡ 1 [MOD primorial 2]} 1 := by
  refine ⟨⟨by omega, member_2⟩, ?_⟩
  intro k hk
  exact hk.1

private theorem case_2 : (2 : ℕ).Prime ∧ (3 : ℕ).Prime ∧
    (∀ p : ℕ, 2 < p → p < 3 → ¬ p.Prime) ∧
    IsLeast {k : ℕ | 0 < k ∧ 3 ^ k ≡ 1 [MOD primorial 2]} 1 := by
  refine ⟨by decide, by decide, ?_, least_2⟩
  intro p hp hpr
  interval_cases p <;> decide

private theorem ord_3_3 : orderOf (5 : ZMod 3) = 2 := by
  apply (orderOf_eq_iff (by omega : 0 < 2)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

set_option maxRecDepth 16384 in
private theorem pow_3_1 : (5 : ZMod 6) ^ 1 = (5 : ZMod 6) := by decide
set_option maxRecDepth 16384 in
private theorem pow_3_2 : (5 : ZMod 6) ^ 2 = (1 : ZMod 6) := by
  calc
    (5 : ZMod 6) ^ 2 = ((5 : ZMod 6) ^ 1) ^ 2 := by
      change (5 : ZMod 6) ^ (1 * 2) = ((5 : ZMod 6) ^ 1) ^ 2
      rw [pow_mul]
    _ = (5 : ZMod 6) ^ 2 := by rw [pow_3_1]
    _ = (1 : ZMod 6) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem member_3 : 5 ^ 2 ≡ 1 [MOD primorial 3] := by
  have hpm : primorial 3 = 6 := by decide
  rw [hpm]
  apply (ZMod.natCast_eq_natCast_iff (5^2) 1 6).mp
  rw [Nat.cast_pow]
  exact pow_3_2

private theorem least_3 :
    IsLeast {k : ℕ | 0 < k ∧ 5 ^ k ≡ 1 [MOD primorial 3]} 2 := by
  refine ⟨⟨by omega, member_3⟩, ?_⟩
  intro k hk
  have hdiv_3 : 2 ∣ k := by
    have hpdiv : 3 ∣ primorial 3 := by decide
    have hx : orderOf (5 : ZMod 3) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_3_3] at hx
    exact hx
  exact Nat.le_of_dvd hk.1 hdiv_3

private theorem case_3 : (3 : ℕ).Prime ∧ (5 : ℕ).Prime ∧
    (∀ p : ℕ, 3 < p → p < 5 → ¬ p.Prime) ∧
    IsLeast {k : ℕ | 0 < k ∧ 5 ^ k ≡ 1 [MOD primorial 3]} 2 := by
  refine ⟨by decide, by decide, ?_, least_3⟩
  intro p hp hpr
  interval_cases p <;> decide

private theorem ord_5_5 : orderOf (7 : ZMod 5) = 4 := by
  apply (orderOf_eq_iff (by omega : 0 < 4)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

set_option maxRecDepth 16384 in
private theorem pow_5_1 : (7 : ZMod 30) ^ 1 = (7 : ZMod 30) := by decide
set_option maxRecDepth 16384 in
private theorem pow_5_2 : (7 : ZMod 30) ^ 2 = (19 : ZMod 30) := by
  calc
    (7 : ZMod 30) ^ 2 = ((7 : ZMod 30) ^ 1) ^ 2 := by
      change (7 : ZMod 30) ^ (1 * 2) = ((7 : ZMod 30) ^ 1) ^ 2
      rw [pow_mul]
    _ = (7 : ZMod 30) ^ 2 := by rw [pow_5_1]
    _ = (19 : ZMod 30) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_5_4 : (7 : ZMod 30) ^ 4 = (1 : ZMod 30) := by
  calc
    (7 : ZMod 30) ^ 4 = ((7 : ZMod 30) ^ 2) ^ 2 := by
      change (7 : ZMod 30) ^ (2 * 2) = ((7 : ZMod 30) ^ 2) ^ 2
      rw [pow_mul]
    _ = (19 : ZMod 30) ^ 2 := by rw [pow_5_2]
    _ = (1 : ZMod 30) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem member_5 : 7 ^ 4 ≡ 1 [MOD primorial 5] := by
  have hpm : primorial 5 = 30 := by decide
  rw [hpm]
  apply (ZMod.natCast_eq_natCast_iff (7^4) 1 30).mp
  rw [Nat.cast_pow]
  exact pow_5_4

private theorem least_5 :
    IsLeast {k : ℕ | 0 < k ∧ 7 ^ k ≡ 1 [MOD primorial 5]} 4 := by
  refine ⟨⟨by omega, member_5⟩, ?_⟩
  intro k hk
  have hdiv_5 : 4 ∣ k := by
    have hpdiv : 5 ∣ primorial 5 := by decide
    have hx : orderOf (7 : ZMod 5) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_5_5] at hx
    exact hx
  exact Nat.le_of_dvd hk.1 hdiv_5

private theorem case_5 : (5 : ℕ).Prime ∧ (7 : ℕ).Prime ∧
    (∀ p : ℕ, 5 < p → p < 7 → ¬ p.Prime) ∧
    IsLeast {k : ℕ | 0 < k ∧ 7 ^ k ≡ 1 [MOD primorial 5]} 4 := by
  refine ⟨by decide, by decide, ?_, least_5⟩
  intro p hp hpr
  interval_cases p <;> decide

private theorem ord_7_3 : orderOf (11 : ZMod 3) = 2 := by
  apply (orderOf_eq_iff (by omega : 0 < 2)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

private theorem ord_7_7 : orderOf (11 : ZMod 7) = 3 := by
  apply (orderOf_eq_iff (by omega : 0 < 3)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

set_option maxRecDepth 16384 in
private theorem pow_7_1 : (11 : ZMod 210) ^ 1 = (11 : ZMod 210) := by decide
set_option maxRecDepth 16384 in
private theorem pow_7_3 : (11 : ZMod 210) ^ 3 = (71 : ZMod 210) := by
  calc
    (11 : ZMod 210) ^ 3 = ((11 : ZMod 210) ^ 1) ^ 2 * 11 := by
      change (11 : ZMod 210) ^ (1 * 2 + 1) = ((11 : ZMod 210) ^ 1) ^ 2 * 11
      rw [pow_add, pow_mul, pow_one]
    _ = (11 : ZMod 210) ^ 2 * 11 := by rw [pow_7_1]
    _ = (71 : ZMod 210) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_7_6 : (11 : ZMod 210) ^ 6 = (1 : ZMod 210) := by
  calc
    (11 : ZMod 210) ^ 6 = ((11 : ZMod 210) ^ 3) ^ 2 := by
      change (11 : ZMod 210) ^ (3 * 2) = ((11 : ZMod 210) ^ 3) ^ 2
      rw [pow_mul]
    _ = (71 : ZMod 210) ^ 2 := by rw [pow_7_3]
    _ = (1 : ZMod 210) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem member_7 : 11 ^ 6 ≡ 1 [MOD primorial 7] := by
  have hpm : primorial 7 = 210 := by decide
  rw [hpm]
  apply (ZMod.natCast_eq_natCast_iff (11^6) 1 210).mp
  rw [Nat.cast_pow]
  exact pow_7_6

private theorem least_7 :
    IsLeast {k : ℕ | 0 < k ∧ 11 ^ k ≡ 1 [MOD primorial 7]} 6 := by
  refine ⟨⟨by omega, member_7⟩, ?_⟩
  intro k hk
  have hdiv_3 : 2 ∣ k := by
    have hpdiv : 3 ∣ primorial 7 := by decide
    have hx : orderOf (11 : ZMod 3) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_7_3] at hx
    exact hx
  have hdiv_7 : 3 ∣ k := by
    have hpdiv : 7 ∣ primorial 7 := by decide
    have hx : orderOf (11 : ZMod 7) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_7_7] at hx
    exact hx
  have h_lcm_1 : Nat.lcm (2) (3) ∣ k := Nat.lcm_dvd hdiv_3 hdiv_7
  have heq : Nat.lcm (2) (3) = 6 := by decide
  rw [heq] at h_lcm_1
  exact Nat.le_of_dvd hk.1 h_lcm_1

private theorem case_7 : (7 : ℕ).Prime ∧ (11 : ℕ).Prime ∧
    (∀ p : ℕ, 7 < p → p < 11 → ¬ p.Prime) ∧
    IsLeast {k : ℕ | 0 < k ∧ 11 ^ k ≡ 1 [MOD primorial 7]} 6 := by
  refine ⟨by decide, by decide, ?_, least_7⟩
  intro p hp hpr
  interval_cases p <;> decide

private theorem ord_11_5 : orderOf (13 : ZMod 5) = 4 := by
  apply (orderOf_eq_iff (by omega : 0 < 4)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

private theorem ord_11_11 : orderOf (13 : ZMod 11) = 10 := by
  apply (orderOf_eq_iff (by omega : 0 < 10)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

set_option maxRecDepth 16384 in
private theorem pow_11_1 : (13 : ZMod 2310) ^ 1 = (13 : ZMod 2310) := by decide
set_option maxRecDepth 16384 in
private theorem pow_11_2 : (13 : ZMod 2310) ^ 2 = (169 : ZMod 2310) := by
  calc
    (13 : ZMod 2310) ^ 2 = ((13 : ZMod 2310) ^ 1) ^ 2 := by
      change (13 : ZMod 2310) ^ (1 * 2) = ((13 : ZMod 2310) ^ 1) ^ 2
      rw [pow_mul]
    _ = (13 : ZMod 2310) ^ 2 := by rw [pow_11_1]
    _ = (169 : ZMod 2310) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_11_5 : (13 : ZMod 2310) ^ 5 = (1693 : ZMod 2310) := by
  calc
    (13 : ZMod 2310) ^ 5 = ((13 : ZMod 2310) ^ 2) ^ 2 * 13 := by
      change (13 : ZMod 2310) ^ (2 * 2 + 1) = ((13 : ZMod 2310) ^ 2) ^ 2 * 13
      rw [pow_add, pow_mul, pow_one]
    _ = (169 : ZMod 2310) ^ 2 * 13 := by rw [pow_11_2]
    _ = (1693 : ZMod 2310) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_11_10 : (13 : ZMod 2310) ^ 10 = (1849 : ZMod 2310) := by
  calc
    (13 : ZMod 2310) ^ 10 = ((13 : ZMod 2310) ^ 5) ^ 2 := by
      change (13 : ZMod 2310) ^ (5 * 2) = ((13 : ZMod 2310) ^ 5) ^ 2
      rw [pow_mul]
    _ = (1693 : ZMod 2310) ^ 2 := by rw [pow_11_5]
    _ = (1849 : ZMod 2310) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_11_20 : (13 : ZMod 2310) ^ 20 = (1 : ZMod 2310) := by
  calc
    (13 : ZMod 2310) ^ 20 = ((13 : ZMod 2310) ^ 10) ^ 2 := by
      change (13 : ZMod 2310) ^ (10 * 2) = ((13 : ZMod 2310) ^ 10) ^ 2
      rw [pow_mul]
    _ = (1849 : ZMod 2310) ^ 2 := by rw [pow_11_10]
    _ = (1 : ZMod 2310) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem member_11 : 13 ^ 20 ≡ 1 [MOD primorial 11] := by
  have hpm : primorial 11 = 2310 := by decide
  rw [hpm]
  apply (ZMod.natCast_eq_natCast_iff (13^20) 1 2310).mp
  rw [Nat.cast_pow]
  exact pow_11_20

private theorem least_11 :
    IsLeast {k : ℕ | 0 < k ∧ 13 ^ k ≡ 1 [MOD primorial 11]} 20 := by
  refine ⟨⟨by omega, member_11⟩, ?_⟩
  intro k hk
  have hdiv_5 : 4 ∣ k := by
    have hpdiv : 5 ∣ primorial 11 := by decide
    have hx : orderOf (13 : ZMod 5) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_11_5] at hx
    exact hx
  have hdiv_11 : 10 ∣ k := by
    have hpdiv : 11 ∣ primorial 11 := by decide
    have hx : orderOf (13 : ZMod 11) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_11_11] at hx
    exact hx
  have h_lcm_1 : Nat.lcm (4) (10) ∣ k := Nat.lcm_dvd hdiv_5 hdiv_11
  have heq : Nat.lcm (4) (10) = 20 := by decide
  rw [heq] at h_lcm_1
  exact Nat.le_of_dvd hk.1 h_lcm_1

private theorem case_11 : (11 : ℕ).Prime ∧ (13 : ℕ).Prime ∧
    (∀ p : ℕ, 11 < p → p < 13 → ¬ p.Prime) ∧
    IsLeast {k : ℕ | 0 < k ∧ 13 ^ k ≡ 1 [MOD primorial 11]} 20 := by
  refine ⟨by decide, by decide, ?_, least_11⟩
  intro p hp hpr
  interval_cases p <;> decide

private theorem ord_13_5 : orderOf (17 : ZMod 5) = 4 := by
  apply (orderOf_eq_iff (by omega : 0 < 4)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

private theorem ord_13_7 : orderOf (17 : ZMod 7) = 6 := by
  apply (orderOf_eq_iff (by omega : 0 < 6)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

private theorem ord_13_11 : orderOf (17 : ZMod 11) = 10 := by
  apply (orderOf_eq_iff (by omega : 0 < 10)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

set_option maxRecDepth 16384 in
private theorem pow_13_1 : (17 : ZMod 30030) ^ 1 = (17 : ZMod 30030) := by decide
set_option maxRecDepth 16384 in
private theorem pow_13_3 : (17 : ZMod 30030) ^ 3 = (4913 : ZMod 30030) := by
  calc
    (17 : ZMod 30030) ^ 3 = ((17 : ZMod 30030) ^ 1) ^ 2 * 17 := by
      change (17 : ZMod 30030) ^ (1 * 2 + 1) = ((17 : ZMod 30030) ^ 1) ^ 2 * 17
      rw [pow_add, pow_mul, pow_one]
    _ = (17 : ZMod 30030) ^ 2 * 17 := by rw [pow_13_1]
    _ = (4913 : ZMod 30030) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_13_7 : (17 : ZMod 30030) ^ 7 = (8753 : ZMod 30030) := by
  calc
    (17 : ZMod 30030) ^ 7 = ((17 : ZMod 30030) ^ 3) ^ 2 * 17 := by
      change (17 : ZMod 30030) ^ (3 * 2 + 1) = ((17 : ZMod 30030) ^ 3) ^ 2 * 17
      rw [pow_add, pow_mul, pow_one]
    _ = (4913 : ZMod 30030) ^ 2 * 17 := by rw [pow_13_3]
    _ = (8753 : ZMod 30030) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_13_15 : (17 : ZMod 30030) ^ 15 = (24023 : ZMod 30030) := by
  calc
    (17 : ZMod 30030) ^ 15 = ((17 : ZMod 30030) ^ 7) ^ 2 * 17 := by
      change (17 : ZMod 30030) ^ (7 * 2 + 1) = ((17 : ZMod 30030) ^ 7) ^ 2 * 17
      rw [pow_add, pow_mul, pow_one]
    _ = (8753 : ZMod 30030) ^ 2 * 17 := by rw [pow_13_7]
    _ = (24023 : ZMod 30030) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_13_30 : (17 : ZMod 30030) ^ 30 = (18019 : ZMod 30030) := by
  calc
    (17 : ZMod 30030) ^ 30 = ((17 : ZMod 30030) ^ 15) ^ 2 := by
      change (17 : ZMod 30030) ^ (15 * 2) = ((17 : ZMod 30030) ^ 15) ^ 2
      rw [pow_mul]
    _ = (24023 : ZMod 30030) ^ 2 := by rw [pow_13_15]
    _ = (18019 : ZMod 30030) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_13_60 : (17 : ZMod 30030) ^ 60 = (1 : ZMod 30030) := by
  calc
    (17 : ZMod 30030) ^ 60 = ((17 : ZMod 30030) ^ 30) ^ 2 := by
      change (17 : ZMod 30030) ^ (30 * 2) = ((17 : ZMod 30030) ^ 30) ^ 2
      rw [pow_mul]
    _ = (18019 : ZMod 30030) ^ 2 := by rw [pow_13_30]
    _ = (1 : ZMod 30030) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem member_13 : 17 ^ 60 ≡ 1 [MOD primorial 13] := by
  have hpm : primorial 13 = 30030 := by decide
  rw [hpm]
  apply (ZMod.natCast_eq_natCast_iff (17^60) 1 30030).mp
  rw [Nat.cast_pow]
  exact pow_13_60

private theorem least_13 :
    IsLeast {k : ℕ | 0 < k ∧ 17 ^ k ≡ 1 [MOD primorial 13]} 60 := by
  refine ⟨⟨by omega, member_13⟩, ?_⟩
  intro k hk
  have hdiv_5 : 4 ∣ k := by
    have hpdiv : 5 ∣ primorial 13 := by decide
    have hx : orderOf (17 : ZMod 5) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_13_5] at hx
    exact hx
  have hdiv_7 : 6 ∣ k := by
    have hpdiv : 7 ∣ primorial 13 := by decide
    have hx : orderOf (17 : ZMod 7) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_13_7] at hx
    exact hx
  have hdiv_11 : 10 ∣ k := by
    have hpdiv : 11 ∣ primorial 13 := by decide
    have hx : orderOf (17 : ZMod 11) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_13_11] at hx
    exact hx
  have h_lcm_1 : Nat.lcm (4) (6) ∣ k := Nat.lcm_dvd hdiv_5 hdiv_7
  have h_lcm_2 : Nat.lcm (Nat.lcm (4) (6)) (10) ∣ k := Nat.lcm_dvd h_lcm_1 hdiv_11
  have heq : Nat.lcm (Nat.lcm (4) (6)) (10) = 60 := by decide
  rw [heq] at h_lcm_2
  exact Nat.le_of_dvd hk.1 h_lcm_2

private theorem case_13 : (13 : ℕ).Prime ∧ (17 : ℕ).Prime ∧
    (∀ p : ℕ, 13 < p → p < 17 → ¬ p.Prime) ∧
    IsLeast {k : ℕ | 0 < k ∧ 17 ^ k ≡ 1 [MOD primorial 13]} 60 := by
  refine ⟨by decide, by decide, ?_, least_13⟩
  intro p hp hpr
  interval_cases p <;> decide

private theorem ord_17_7 : orderOf (19 : ZMod 7) = 6 := by
  apply (orderOf_eq_iff (by omega : 0 < 6)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

private theorem ord_17_11 : orderOf (19 : ZMod 11) = 10 := by
  apply (orderOf_eq_iff (by omega : 0 < 10)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

private theorem ord_17_17 : orderOf (19 : ZMod 17) = 8 := by
  apply (orderOf_eq_iff (by omega : 0 < 8)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

set_option maxRecDepth 16384 in
private theorem pow_17_1 : (19 : ZMod 510510) ^ 1 = (19 : ZMod 510510) := by decide
set_option maxRecDepth 16384 in
private theorem pow_17_3 : (19 : ZMod 510510) ^ 3 = (6859 : ZMod 510510) := by
  calc
    (19 : ZMod 510510) ^ 3 = ((19 : ZMod 510510) ^ 1) ^ 2 * 19 := by
      change (19 : ZMod 510510) ^ (1 * 2 + 1) = ((19 : ZMod 510510) ^ 1) ^ 2 * 19
      rw [pow_add, pow_mul, pow_one]
    _ = (19 : ZMod 510510) ^ 2 * 19 := by rw [pow_17_1]
    _ = (6859 : ZMod 510510) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_17_7 : (19 : ZMod 510510) ^ 7 = (479239 : ZMod 510510) := by
  calc
    (19 : ZMod 510510) ^ 7 = ((19 : ZMod 510510) ^ 3) ^ 2 * 19 := by
      change (19 : ZMod 510510) ^ (3 * 2 + 1) = ((19 : ZMod 510510) ^ 3) ^ 2 * 19
      rw [pow_add, pow_mul, pow_one]
    _ = (6859 : ZMod 510510) ^ 2 * 19 := by rw [pow_17_3]
    _ = (479239 : ZMod 510510) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_17_15 : (19 : ZMod 510510) ^ 15 = (132439 : ZMod 510510) := by
  calc
    (19 : ZMod 510510) ^ 15 = ((19 : ZMod 510510) ^ 7) ^ 2 * 19 := by
      change (19 : ZMod 510510) ^ (7 * 2 + 1) = ((19 : ZMod 510510) ^ 7) ^ 2 * 19
      rw [pow_add, pow_mul, pow_one]
    _ = (479239 : ZMod 510510) ^ 2 * 19 := by rw [pow_17_7]
    _ = (132439 : ZMod 510510) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_17_30 : (19 : ZMod 510510) ^ 30 = (496651 : ZMod 510510) := by
  calc
    (19 : ZMod 510510) ^ 30 = ((19 : ZMod 510510) ^ 15) ^ 2 := by
      change (19 : ZMod 510510) ^ (15 * 2) = ((19 : ZMod 510510) ^ 15) ^ 2
      rw [pow_mul]
    _ = (132439 : ZMod 510510) ^ 2 := by rw [pow_17_15]
    _ = (496651 : ZMod 510510) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_17_60 : (19 : ZMod 510510) ^ 60 = (120121 : ZMod 510510) := by
  calc
    (19 : ZMod 510510) ^ 60 = ((19 : ZMod 510510) ^ 30) ^ 2 := by
      change (19 : ZMod 510510) ^ (30 * 2) = ((19 : ZMod 510510) ^ 30) ^ 2
      rw [pow_mul]
    _ = (496651 : ZMod 510510) ^ 2 := by rw [pow_17_30]
    _ = (120121 : ZMod 510510) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_17_120 : (19 : ZMod 510510) ^ 120 = (1 : ZMod 510510) := by
  calc
    (19 : ZMod 510510) ^ 120 = ((19 : ZMod 510510) ^ 60) ^ 2 := by
      change (19 : ZMod 510510) ^ (60 * 2) = ((19 : ZMod 510510) ^ 60) ^ 2
      rw [pow_mul]
    _ = (120121 : ZMod 510510) ^ 2 := by rw [pow_17_60]
    _ = (1 : ZMod 510510) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem member_17 : 19 ^ 120 ≡ 1 [MOD primorial 17] := by
  have hpm : primorial 17 = 510510 := by decide
  rw [hpm]
  apply (ZMod.natCast_eq_natCast_iff (19^120) 1 510510).mp
  rw [Nat.cast_pow]
  exact pow_17_120

private theorem least_17 :
    IsLeast {k : ℕ | 0 < k ∧ 19 ^ k ≡ 1 [MOD primorial 17]} 120 := by
  refine ⟨⟨by omega, member_17⟩, ?_⟩
  intro k hk
  have hdiv_7 : 6 ∣ k := by
    have hpdiv : 7 ∣ primorial 17 := by decide
    have hx : orderOf (19 : ZMod 7) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_17_7] at hx
    exact hx
  have hdiv_11 : 10 ∣ k := by
    have hpdiv : 11 ∣ primorial 17 := by decide
    have hx : orderOf (19 : ZMod 11) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_17_11] at hx
    exact hx
  have hdiv_17 : 8 ∣ k := by
    have hpdiv : 17 ∣ primorial 17 := by decide
    have hx : orderOf (19 : ZMod 17) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_17_17] at hx
    exact hx
  have h_lcm_1 : Nat.lcm (6) (10) ∣ k := Nat.lcm_dvd hdiv_7 hdiv_11
  have h_lcm_2 : Nat.lcm (Nat.lcm (6) (10)) (8) ∣ k := Nat.lcm_dvd h_lcm_1 hdiv_17
  have heq : Nat.lcm (Nat.lcm (6) (10)) (8) = 120 := by decide
  rw [heq] at h_lcm_2
  exact Nat.le_of_dvd hk.1 h_lcm_2

private theorem case_17 : (17 : ℕ).Prime ∧ (19 : ℕ).Prime ∧
    (∀ p : ℕ, 17 < p → p < 19 → ¬ p.Prime) ∧
    IsLeast {k : ℕ | 0 < k ∧ 19 ^ k ≡ 1 [MOD primorial 17]} 120 := by
  refine ⟨by decide, by decide, ?_, least_17⟩
  intro p hp hpr
  interval_cases p <;> decide

private theorem ord_19_17 : orderOf (23 : ZMod 17) = 16 := by
  apply (orderOf_eq_iff (by omega : 0 < 16)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

private theorem ord_19_19 : orderOf (23 : ZMod 19) = 9 := by
  apply (orderOf_eq_iff (by omega : 0 < 9)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

set_option maxRecDepth 16384 in
private theorem pow_19_1 : (23 : ZMod 9699690) ^ 1 = (23 : ZMod 9699690) := by decide
set_option maxRecDepth 16384 in
private theorem pow_19_2 : (23 : ZMod 9699690) ^ 2 = (529 : ZMod 9699690) := by
  calc
    (23 : ZMod 9699690) ^ 2 = ((23 : ZMod 9699690) ^ 1) ^ 2 := by
      change (23 : ZMod 9699690) ^ (1 * 2) = ((23 : ZMod 9699690) ^ 1) ^ 2
      rw [pow_mul]
    _ = (23 : ZMod 9699690) ^ 2 := by rw [pow_19_1]
    _ = (529 : ZMod 9699690) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_19_4 : (23 : ZMod 9699690) ^ 4 = (279841 : ZMod 9699690) := by
  calc
    (23 : ZMod 9699690) ^ 4 = ((23 : ZMod 9699690) ^ 2) ^ 2 := by
      change (23 : ZMod 9699690) ^ (2 * 2) = ((23 : ZMod 9699690) ^ 2) ^ 2
      rw [pow_mul]
    _ = (529 : ZMod 9699690) ^ 2 := by rw [pow_19_2]
    _ = (279841 : ZMod 9699690) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_19_9 : (23 : ZMod 9699690) ^ 9 = (7525673 : ZMod 9699690) := by
  calc
    (23 : ZMod 9699690) ^ 9 = ((23 : ZMod 9699690) ^ 4) ^ 2 * 23 := by
      change (23 : ZMod 9699690) ^ (4 * 2 + 1) = ((23 : ZMod 9699690) ^ 4) ^ 2 * 23
      rw [pow_add, pow_mul, pow_one]
    _ = (279841 : ZMod 9699690) ^ 2 * 23 := by rw [pow_19_4]
    _ = (7525673 : ZMod 9699690) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_19_18 : (23 : ZMod 9699690) ^ 18 = (1369369 : ZMod 9699690) := by
  calc
    (23 : ZMod 9699690) ^ 18 = ((23 : ZMod 9699690) ^ 9) ^ 2 := by
      change (23 : ZMod 9699690) ^ (9 * 2) = ((23 : ZMod 9699690) ^ 9) ^ 2
      rw [pow_mul]
    _ = (7525673 : ZMod 9699690) ^ 2 := by rw [pow_19_9]
    _ = (1369369 : ZMod 9699690) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_19_36 : (23 : ZMod 9699690) ^ 36 = (7987981 : ZMod 9699690) := by
  calc
    (23 : ZMod 9699690) ^ 36 = ((23 : ZMod 9699690) ^ 18) ^ 2 := by
      change (23 : ZMod 9699690) ^ (18 * 2) = ((23 : ZMod 9699690) ^ 18) ^ 2
      rw [pow_mul]
    _ = (1369369 : ZMod 9699690) ^ 2 := by rw [pow_19_18]
    _ = (7987981 : ZMod 9699690) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_19_72 : (23 : ZMod 9699690) ^ 72 = (1141141 : ZMod 9699690) := by
  calc
    (23 : ZMod 9699690) ^ 72 = ((23 : ZMod 9699690) ^ 36) ^ 2 := by
      change (23 : ZMod 9699690) ^ (36 * 2) = ((23 : ZMod 9699690) ^ 36) ^ 2
      rw [pow_mul]
    _ = (7987981 : ZMod 9699690) ^ 2 := by rw [pow_19_36]
    _ = (1141141 : ZMod 9699690) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_19_144 : (23 : ZMod 9699690) ^ 144 = (1 : ZMod 9699690) := by
  calc
    (23 : ZMod 9699690) ^ 144 = ((23 : ZMod 9699690) ^ 72) ^ 2 := by
      change (23 : ZMod 9699690) ^ (72 * 2) = ((23 : ZMod 9699690) ^ 72) ^ 2
      rw [pow_mul]
    _ = (1141141 : ZMod 9699690) ^ 2 := by rw [pow_19_72]
    _ = (1 : ZMod 9699690) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem member_19 : 23 ^ 144 ≡ 1 [MOD primorial 19] := by
  have hpm : primorial 19 = 9699690 := by decide
  rw [hpm]
  apply (ZMod.natCast_eq_natCast_iff (23^144) 1 9699690).mp
  rw [Nat.cast_pow]
  exact pow_19_144

private theorem least_19 :
    IsLeast {k : ℕ | 0 < k ∧ 23 ^ k ≡ 1 [MOD primorial 19]} 144 := by
  refine ⟨⟨by omega, member_19⟩, ?_⟩
  intro k hk
  have hdiv_17 : 16 ∣ k := by
    have hpdiv : 17 ∣ primorial 19 := by decide
    have hx : orderOf (23 : ZMod 17) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_19_17] at hx
    exact hx
  have hdiv_19 : 9 ∣ k := by
    have hpdiv : 19 ∣ primorial 19 := by decide
    have hx : orderOf (23 : ZMod 19) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_19_19] at hx
    exact hx
  have h_lcm_1 : Nat.lcm (16) (9) ∣ k := Nat.lcm_dvd hdiv_17 hdiv_19
  have heq : Nat.lcm (16) (9) = 144 := by decide
  rw [heq] at h_lcm_1
  exact Nat.le_of_dvd hk.1 h_lcm_1

private theorem case_19 : (19 : ℕ).Prime ∧ (23 : ℕ).Prime ∧
    (∀ p : ℕ, 19 < p → p < 23 → ¬ p.Prime) ∧
    IsLeast {k : ℕ | 0 < k ∧ 23 ^ k ≡ 1 [MOD primorial 19]} 144 := by
  refine ⟨by decide, by decide, ?_, least_19⟩
  intro p hp hpr
  interval_cases p <;> decide

private theorem ord_23_11 : orderOf (29 : ZMod 11) = 10 := by
  apply (orderOf_eq_iff (by omega : 0 < 10)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

private theorem ord_23_17 : orderOf (29 : ZMod 17) = 16 := by
  apply (orderOf_eq_iff (by omega : 0 < 16)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

private theorem ord_23_19 : orderOf (29 : ZMod 19) = 18 := by
  apply (orderOf_eq_iff (by omega : 0 < 18)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

private theorem ord_23_23 : orderOf (29 : ZMod 23) = 11 := by
  apply (orderOf_eq_iff (by omega : 0 < 11)).mpr
  constructor
  · decide
  · intro j hj hjp
    interval_cases j <;> decide

set_option maxRecDepth 16384 in
private theorem pow_23_1 : (29 : ZMod 223092870) ^ 1 = (29 : ZMod 223092870) := by decide
set_option maxRecDepth 16384 in
private theorem pow_23_3 : (29 : ZMod 223092870) ^ 3 = (24389 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 3 = ((29 : ZMod 223092870) ^ 1) ^ 2 * 29 := by
      change (29 : ZMod 223092870) ^ (1 * 2 + 1) = ((29 : ZMod 223092870) ^ 1) ^ 2 * 29
      rw [pow_add, pow_mul, pow_one]
    _ = (29 : ZMod 223092870) ^ 2 * 29 := by rw [pow_23_1]
    _ = (24389 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_7 : (29 : ZMod 223092870) ^ 7 = (71725319 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 7 = ((29 : ZMod 223092870) ^ 3) ^ 2 * 29 := by
      change (29 : ZMod 223092870) ^ (3 * 2 + 1) = ((29 : ZMod 223092870) ^ 3) ^ 2 * 29
      rw [pow_add, pow_mul, pow_one]
    _ = (24389 : ZMod 223092870) ^ 2 * 29 := by rw [pow_23_3]
    _ = (71725319 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_15 : (29 : ZMod 223092870) ^ 15 = (100515689 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 15 = ((29 : ZMod 223092870) ^ 7) ^ 2 * 29 := by
      change (29 : ZMod 223092870) ^ (7 * 2 + 1) = ((29 : ZMod 223092870) ^ 7) ^ 2 * 29
      rw [pow_add, pow_mul, pow_one]
    _ = (71725319 : ZMod 223092870) ^ 2 * 29 := by rw [pow_23_7]
    _ = (100515689 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_30 : (29 : ZMod 223092870) ^ 30 = (163543381 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 30 = ((29 : ZMod 223092870) ^ 15) ^ 2 := by
      change (29 : ZMod 223092870) ^ (15 * 2) = ((29 : ZMod 223092870) ^ 15) ^ 2
      rw [pow_mul]
    _ = (100515689 : ZMod 223092870) ^ 2 := by rw [pow_23_15]
    _ = (163543381 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_61 : (29 : ZMod 223092870) ^ 61 = (122402309 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 61 = ((29 : ZMod 223092870) ^ 30) ^ 2 * 29 := by
      change (29 : ZMod 223092870) ^ (30 * 2 + 1) = ((29 : ZMod 223092870) ^ 30) ^ 2 * 29
      rw [pow_add, pow_mul, pow_one]
    _ = (163543381 : ZMod 223092870) ^ 2 * 29 := by rw [pow_23_30]
    _ = (122402309 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_123 : (29 : ZMod 223092870) ^ 123 = (92216489 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 123 = ((29 : ZMod 223092870) ^ 61) ^ 2 * 29 := by
      change (29 : ZMod 223092870) ^ (61 * 2 + 1) = ((29 : ZMod 223092870) ^ 61) ^ 2 * 29
      rw [pow_add, pow_mul, pow_one]
    _ = (122402309 : ZMod 223092870) ^ 2 * 29 := by rw [pow_23_61]
    _ = (92216489 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_247 : (29 : ZMod 223092870) ^ 247 = (218241689 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 247 = ((29 : ZMod 223092870) ^ 123) ^ 2 * 29 := by
      change (29 : ZMod 223092870) ^ (123 * 2 + 1) = ((29 : ZMod 223092870) ^ 123) ^ 2 * 29
      rw [pow_add, pow_mul, pow_one]
    _ = (92216489 : ZMod 223092870) ^ 2 * 29 := by rw [pow_23_123]
    _ = (218241689 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_495 : (29 : ZMod 223092870) ^ 495 = (163308419 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 495 = ((29 : ZMod 223092870) ^ 247) ^ 2 * 29 := by
      change (29 : ZMod 223092870) ^ (247 * 2 + 1) = ((29 : ZMod 223092870) ^ 247) ^ 2 * 29
      rw [pow_add, pow_mul, pow_one]
    _ = (218241689 : ZMod 223092870) ^ 2 * 29 := by rw [pow_23_247]
    _ = (163308419 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_990 : (29 : ZMod 223092870) ^ 990 = (118107991 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 990 = ((29 : ZMod 223092870) ^ 495) ^ 2 := by
      change (29 : ZMod 223092870) ^ (495 * 2) = ((29 : ZMod 223092870) ^ 495) ^ 2
      rw [pow_mul]
    _ = (163308419 : ZMod 223092870) ^ 2 := by rw [pow_23_495]
    _ = (118107991 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_1980 : (29 : ZMod 223092870) ^ 1980 = (104984881 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 1980 = ((29 : ZMod 223092870) ^ 990) ^ 2 := by
      change (29 : ZMod 223092870) ^ (990 * 2) = ((29 : ZMod 223092870) ^ 990) ^ 2
      rw [pow_mul]
    _ = (118107991 : ZMod 223092870) ^ 2 := by rw [pow_23_990]
    _ = (104984881 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_3960 : (29 : ZMod 223092870) ^ 3960 = (78738661 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 3960 = ((29 : ZMod 223092870) ^ 1980) ^ 2 := by
      calc
        (29 : ZMod 223092870) ^ 3960 = (29 : ZMod 223092870) ^ (1980 * 2) :=
          congrArg (fun k : ℕ => (29 : ZMod 223092870) ^ k) (by omega)
        _ = ((29 : ZMod 223092870) ^ 1980) ^ 2 := by rw [pow_mul]
    _ = (104984881 : ZMod 223092870) ^ 2 := by rw [pow_23_1980]
    _ = (78738661 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem pow_23_7920 : (29 : ZMod 223092870) ^ 7920 = (1 : ZMod 223092870) := by
  calc
    (29 : ZMod 223092870) ^ 7920 = ((29 : ZMod 223092870) ^ 3960) ^ 2 := by
      calc
        (29 : ZMod 223092870) ^ 7920 = (29 : ZMod 223092870) ^ (3960 * 2) :=
          congrArg (fun k : ℕ => (29 : ZMod 223092870) ^ k) (by omega)
        _ = ((29 : ZMod 223092870) ^ 3960) ^ 2 := by rw [pow_mul]
    _ = (78738661 : ZMod 223092870) ^ 2 := by rw [pow_23_3960]
    _ = (1 : ZMod 223092870) := by rw [pow_two]; decide

set_option maxRecDepth 16384 in
private theorem member_23 : 29 ^ 7920 ≡ 1 [MOD primorial 23] := by
  have hpm : primorial 23 = 223092870 := by decide
  rw [hpm]
  apply (ZMod.natCast_eq_natCast_iff (29^7920) 1 223092870).mp
  rw [Nat.cast_pow]
  exact pow_23_7920

private theorem least_23 :
    IsLeast {k : ℕ | 0 < k ∧ 29 ^ k ≡ 1 [MOD primorial 23]} 7920 := by
  refine ⟨⟨by omega, member_23⟩, ?_⟩
  intro k hk
  have hdiv_11 : 10 ∣ k := by
    have hpdiv : 11 ∣ primorial 23 := by decide
    have hx : orderOf (29 : ZMod 11) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_23_11] at hx
    exact hx
  have hdiv_17 : 16 ∣ k := by
    have hpdiv : 17 ∣ primorial 23 := by decide
    have hx : orderOf (29 : ZMod 17) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_23_17] at hx
    exact hx
  have hdiv_19 : 18 ∣ k := by
    have hpdiv : 19 ∣ primorial 23 := by decide
    have hx : orderOf (29 : ZMod 19) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_23_19] at hx
    exact hx
  have hdiv_23 : 11 ∣ k := by
    have hpdiv : 23 ∣ primorial 23 := by decide
    have hx : orderOf (29 : ZMod 23) ∣ k := divides_exponent hpdiv hk.2
    rw [ord_23_23] at hx
    exact hx
  have h_lcm_1 : Nat.lcm (10) (16) ∣ k := Nat.lcm_dvd hdiv_11 hdiv_17
  have h_lcm_2 : Nat.lcm (Nat.lcm (10) (16)) (18) ∣ k := Nat.lcm_dvd h_lcm_1 hdiv_19
  have h_lcm_3 : Nat.lcm (Nat.lcm (Nat.lcm (10) (16)) (18)) (11) ∣ k := Nat.lcm_dvd h_lcm_2 hdiv_23
  have heq : Nat.lcm (Nat.lcm (Nat.lcm (10) (16)) (18)) (11) = 7920 := by decide
  rw [heq] at h_lcm_3
  exact Nat.le_of_dvd hk.1 h_lcm_3

private theorem case_23 : (23 : ℕ).Prime ∧ (29 : ℕ).Prime ∧
    (∀ p : ℕ, 23 < p → p < 29 → ¬ p.Prime) ∧
    IsLeast {k : ℕ | 0 < k ∧ 29 ^ k ≡ 1 [MOD primorial 23]} 7920 := by
  refine ⟨by decide, by decide, ?_, least_23⟩
  intro p hp hpr
  interval_cases p <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_364413.main := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h | h | h | h | h | h | h | h
  · subst t
    exact case_2
  · subst t
    exact case_3
  · subst t
    exact case_5
  · subst t
    exact case_7
  · subst t
    exact case_11
  · subst t
    exact case_13
  · subst t
    exact case_17
  · subst t
    exact case_19
  · subst t
    exact case_23
