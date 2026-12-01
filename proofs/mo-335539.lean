import OMAStatements.S_mo_335539
import Mathlib

open OMA.S_mo_335539 Polynomial

/-! Proof: work modulo `X^10`. `Cp n` is the truncation below degree 10 of
`∏_{i=1}^{n} (1 - X^i)^i`; each step `Cp (n-1) · (1 - X^n)^n ≡ Cp n` is an explicit polynomial
identity, and for `i ≥ 10` the factor `(1 - X^i)^i` is `≡ 1`. So the partial product is
`≡ Cp 9 = 1 - X - 2X² - X³ + 4X⁵ + 4X⁶ + 7X⁷ + 3X⁸ - 2X⁹` for every `N ≥ 9`. -/

private noncomputable def Cp : ℕ → ℤ[X]
  | 0 => 1
  | 1 => 1 - X
  | 2 => 1 - X - 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 - X ^ 5
  | 3 => 1 - X - 2 * X ^ 2 - X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 - 3 * X ^ 6 - 6 * X ^ 7 - 3 * X ^ 8 + 5 * X ^ 9
  | 4 => 1 - X - 2 * X ^ 2 - X ^ 3 + 9 * X ^ 5 + 5 * X ^ 6 - 2 * X ^ 7 - 13 * X ^ 8 - 21 * X ^ 9
  | 5 => 1 - X - 2 * X ^ 2 - X ^ 3 + 4 * X ^ 5 + 10 * X ^ 6 + 8 * X ^ 7 - 8 * X ^ 8 - 21 * X ^ 9
  | 6 => 1 - X - 2 * X ^ 2 - X ^ 3 + 4 * X ^ 5 + 4 * X ^ 6 + 14 * X ^ 7 + 4 * X ^ 8 - 15 * X ^ 9
  | 7 => 1 - X - 2 * X ^ 2 - X ^ 3 + 4 * X ^ 5 + 4 * X ^ 6 + 7 * X ^ 7 + 11 * X ^ 8 - X ^ 9
  | 8 => 1 - X - 2 * X ^ 2 - X ^ 3 + 4 * X ^ 5 + 4 * X ^ 6 + 7 * X ^ 7 + 3 * X ^ 8 + 7 * X ^ 9
  | _ + 9 => 1 - X - 2 * X ^ 2 - X ^ 3 + 4 * X ^ 5 + 4 * X ^ 6 + 7 * X ^ 7 + 3 * X ^ 8 - 2 * X ^ 9

set_option maxHeartbeats 4000000 in
private theorem st1 : Cp 0 * (1 - X ^ 1) ^ 1 - Cp 1 = X ^ 10 * (0) := by
  simp only [Cp]; ring
set_option maxHeartbeats 4000000 in
private theorem st2 : Cp 1 * (1 - X ^ 2) ^ 2 - Cp 2 = X ^ 10 * (0) := by
  simp only [Cp]; ring
set_option maxHeartbeats 4000000 in
private theorem st3 : Cp 2 * (1 - X ^ 3) ^ 3 - Cp 3 = X ^ 10 * (4 - X - 2 * X ^ 2 - X ^ 3 + X ^ 4) := by
  simp only [Cp]; ring
set_option maxHeartbeats 4000000 in
private theorem st4 : Cp 3 * (1 - X ^ 4) ^ 4 - Cp 4 = X ^ 10 * (18 * X + 32 * X ^ 2 + 14 * X ^ 3 - 10 * X ^ 4 - 32 * X ^ 5 - 33 * X ^ 6 + 9 * X ^ 7 + 10 * X ^ 8 + 23 * X ^ 9 + 16 * X ^ 10 - 15 * X ^ 11 - 3 * X ^ 12 - 6 * X ^ 13 - 3 * X ^ 14 + 5 * X ^ 15) := by
  simp only [Cp]; ring
set_option maxHeartbeats 4000000 in
private theorem st5 : Cp 4 * (1 - X ^ 5) ^ 5 - Cp 5 = X ^ 10 * (-35 - 35 * X - 10 * X ^ 2 + 55 * X ^ 3 + 105 * X ^ 4 + 80 * X ^ 5 + 60 * X ^ 6 - 120 * X ^ 8 - 210 * X ^ 9 - 85 * X ^ 10 - 55 * X ^ 11 + 10 * X ^ 12 + 125 * X ^ 13 + 210 * X ^ 14 + 44 * X ^ 15 + 26 * X ^ 16 - 8 * X ^ 17 - 64 * X ^ 18 - 105 * X ^ 19 - 9 * X ^ 20 - 5 * X ^ 21 + 2 * X ^ 22 + 13 * X ^ 23 + 21 * X ^ 24) := by
  simp only [Cp]; ring
set_option maxHeartbeats 4000000 in
private theorem st6 : Cp 5 * (1 - X ^ 6) ^ 6 - Cp 6 = X ^ 10 * (-24 * X - 45 * X ^ 2 - 63 * X ^ 3 + 18 * X ^ 4 + 111 * X ^ 5 + 60 * X ^ 7 + 130 * X ^ 8 + 140 * X ^ 9 - 80 * X ^ 10 - 295 * X ^ 11 - 80 * X ^ 13 - 185 * X ^ 14 - 175 * X ^ 15 + 130 * X ^ 16 + 405 * X ^ 17 + 60 * X ^ 19 + 144 * X ^ 20 + 126 * X ^ 21 - 108 * X ^ 22 - 309 * X ^ 23 - 24 * X ^ 25 - 59 * X ^ 26 - 49 * X ^ 27 + 46 * X ^ 28 + 125 * X ^ 29 + 4 * X ^ 31 + 10 * X ^ 32 + 8 * X ^ 33 - 8 * X ^ 34 - 21 * X ^ 35) := by
  simp only [Cp]; ring
set_option maxHeartbeats 4000000 in
private theorem st7 : Cp 6 * (1 - X ^ 7) ^ 7 - Cp 7 = X ^ 10 * (7 - 28 * X ^ 2 - 28 * X ^ 3 - 77 * X ^ 4 - 49 * X ^ 5 + 63 * X ^ 6 - 21 * X ^ 7 + 84 * X ^ 9 + 84 * X ^ 10 + 259 * X ^ 11 + 119 * X ^ 12 - 245 * X ^ 13 + 35 * X ^ 14 - 140 * X ^ 16 - 140 * X ^ 17 - 455 * X ^ 18 - 175 * X ^ 19 + 455 * X ^ 20 - 35 * X ^ 21 + 140 * X ^ 23 + 140 * X ^ 24 + 469 * X ^ 25 + 161 * X ^ 26 - 483 * X ^ 27 + 21 * X ^ 28 - 84 * X ^ 30 - 84 * X ^ 31 - 287 * X ^ 32 - 91 * X ^ 33 + 301 * X ^ 34 - 7 * X ^ 35 + 28 * X ^ 37 + 28 * X ^ 38 + 97 * X ^ 39 + 29 * X ^ 40 - 103 * X ^ 41 + X ^ 42 - 4 * X ^ 44 - 4 * X ^ 45 - 14 * X ^ 46 - 4 * X ^ 47 + 15 * X ^ 48) := by
  simp only [Cp]; ring
set_option maxHeartbeats 4000000 in
private theorem st8 : Cp 7 * (1 - X ^ 8) ^ 8 - Cp 8 = X ^ 10 * (16 + 8 * X - 32 * X ^ 3 - 32 * X ^ 4 - 56 * X ^ 5 - 60 * X ^ 6 - 20 * X ^ 7 - 56 * X ^ 8 - 28 * X ^ 9 + 112 * X ^ 11 + 112 * X ^ 12 + 196 * X ^ 13 + 252 * X ^ 14 + 28 * X ^ 15 + 112 * X ^ 16 + 56 * X ^ 17 - 224 * X ^ 19 - 224 * X ^ 20 - 392 * X ^ 21 - 546 * X ^ 22 - 14 * X ^ 23 - 140 * X ^ 24 - 70 * X ^ 25 + 280 * X ^ 27 + 280 * X ^ 28 + 490 * X ^ 29 + 714 * X ^ 30 - 14 * X ^ 31 + 112 * X ^ 32 + 56 * X ^ 33 - 224 * X ^ 35 - 224 * X ^ 36 - 392 * X ^ 37 - 588 * X ^ 38 + 28 * X ^ 39 - 56 * X ^ 40 - 28 * X ^ 41 + 112 * X ^ 43 + 112 * X ^ 44 + 196 * X ^ 45 + 300 * X ^ 46 - 20 * X ^ 47 + 16 * X ^ 48 + 8 * X ^ 49 - 32 * X ^ 51 - 32 * X ^ 52 - 56 * X ^ 53 - 87 * X ^ 54 + 7 * X ^ 55 - 2 * X ^ 56 - X ^ 57 + 4 * X ^ 59 + 4 * X ^ 60 + 7 * X ^ 61 + 11 * X ^ 62 - X ^ 63) := by
  simp only [Cp]; ring
set_option maxHeartbeats 4000000 in
private theorem st9 : Cp 8 * (1 - X ^ 9) ^ 9 - Cp 9 = X ^ 10 * (9 + 18 * X + 9 * X ^ 2 - 36 * X ^ 4 - 36 * X ^ 5 - 63 * X ^ 6 - 27 * X ^ 7 - 27 * X ^ 8 - 36 * X ^ 9 - 72 * X ^ 10 - 36 * X ^ 11 + 144 * X ^ 13 + 144 * X ^ 14 + 252 * X ^ 15 + 108 * X ^ 16 + 168 * X ^ 17 + 84 * X ^ 18 + 168 * X ^ 19 + 84 * X ^ 20 - 336 * X ^ 22 - 336 * X ^ 23 - 588 * X ^ 24 - 252 * X ^ 25 - 462 * X ^ 26 - 126 * X ^ 27 - 252 * X ^ 28 - 126 * X ^ 29 + 504 * X ^ 31 + 504 * X ^ 32 + 882 * X ^ 33 + 378 * X ^ 34 + 756 * X ^ 35 + 126 * X ^ 36 + 252 * X ^ 37 + 126 * X ^ 38 - 504 * X ^ 40 - 504 * X ^ 41 - 882 * X ^ 42 - 378 * X ^ 43 - 798 * X ^ 44 - 84 * X ^ 45 - 168 * X ^ 46 - 84 * X ^ 47 + 336 * X ^ 49 + 336 * X ^ 50 + 588 * X ^ 51 + 252 * X ^ 52 + 552 * X ^ 53 + 36 * X ^ 54 + 72 * X ^ 55 + 36 * X ^ 56 - 144 * X ^ 58 - 144 * X ^ 59 - 252 * X ^ 60 - 108 * X ^ 61 - 243 * X ^ 62 - 9 * X ^ 63 - 18 * X ^ 64 - 9 * X ^ 65 + 36 * X ^ 67 + 36 * X ^ 68 + 63 * X ^ 69 + 27 * X ^ 70 + 62 * X ^ 71 + X ^ 72 + 2 * X ^ 73 + X ^ 74 - 4 * X ^ 76 - 4 * X ^ 77 - 7 * X ^ 78 - 3 * X ^ 79 - 7 * X ^ 80) := by
  simp only [Cp]; ring

private theorem big (i : ℕ) (hi : 10 ≤ i) : (X : ℤ[X]) ^ 10 ∣ (1 - X ^ i) ^ i - 1 := by
  have h1 : (1 - (X : ℤ[X]) ^ i) - 1 ∣ (1 - X ^ i) ^ i - 1 ^ i := sub_dvd_pow_sub_pow _ _ _
  rw [one_pow, show (1 - (X : ℤ[X]) ^ i) - 1 = -(X ^ i) by ring, neg_dvd] at h1
  exact (pow_dvd_pow X hi).trans h1

private theorem step (n : ℕ) (hn : n < 9) :
    (X : ℤ[X]) ^ 10 ∣ Cp n * (1 - X ^ (n + 1)) ^ (n + 1) - Cp (n + 1) := by
  interval_cases n
  · exact ⟨_, st1⟩
  · exact ⟨_, st2⟩
  · exact ⟨_, st3⟩
  · exact ⟨_, st4⟩
  · exact ⟨_, st5⟩
  · exact ⟨_, st6⟩
  · exact ⟨_, st7⟩
  · exact ⟨_, st8⟩
  · exact ⟨_, st9⟩

private theorem chain (N : ℕ) :
    (X : ℤ[X]) ^ 10 ∣ (∏ i ∈ Finset.Icc 1 N, (1 - X ^ i) ^ i : ℤ[X]) - Cp N := by
  induction N with
  | zero => simp [Cp]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    obtain ⟨Q, hQ⟩ := ih
    by_cases hn : 9 ≤ n
    · obtain ⟨R, hR⟩ := big (n + 1) (by omega)
      have e1 : Cp (n + 1) = Cp n := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
        rfl
      refine ⟨Q * (1 - X ^ (n + 1)) ^ (n + 1) + Cp n * R, ?_⟩
      rw [e1]
      linear_combination ((1 - X ^ (n + 1)) ^ (n + 1)) * hQ + Cp n * hR
    · obtain ⟨R, hR⟩ := step n (by omega)
      refine ⟨Q * (1 - X ^ (n + 1)) ^ (n + 1) + R, ?_⟩
      linear_combination ((1 - X ^ (n + 1)) ^ (n + 1)) * hQ + hR

theorem OMA.solution : type_of% @OMA.S_mo_335539.main := by
  intro N hN k hk
  obtain ⟨Q, hQ⟩ := chain N
  have hC : Cp N = Cp 9 := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 9 := ⟨N - 9, by omega⟩
    rfl
  rw [hC] at hQ
  have e : (∏ i ∈ Finset.Icc 1 N, (1 - X ^ i) ^ i : ℤ[X]) = Cp 9 + X ^ 10 * Q := by
    rw [← hQ]; ring
  rw [e, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
  interval_cases k <;> simp [Cp, claimed, coeff_X, coeff_one, coeff_X_pow] <;> norm_num
