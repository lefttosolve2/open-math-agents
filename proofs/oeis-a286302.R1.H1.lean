import OMAReductions.R_oeis_a286302_R1

-- Step oeis-a286302.R1.H1: hypothesis H1 of reduction oeis-a286302.R1
-- Credit: @edward

open OMA.S_oeis_a286302

private lemma two_le_a133364_of_exists (n m1 m2 : ℕ) (hne : m1 ≠ m2)
    (h1 : m1 < n ∧ IsPowerful m1 ∧ Nat.Prime (n - m1))
    (h2 : m2 < n ∧ IsPowerful m2 ∧ Nat.Prime (n - m2)) : 2 ≤ a133364 n := by
  have hsub : {m : ℕ | m < n ∧ IsPowerful m ∧ Nat.Prime (n - m)} ⊆ ↑(Finset.range n) := by
    intro m hm
    simp only [Set.mem_ofPred_eq] at hm
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hm.1)
  have hfin : {m : ℕ | m < n ∧ IsPowerful m ∧ Nat.Prime (n - m)}.Finite :=
    (Finset.finite_toSet _).subset hsub
  have hsub2 : ({m1, m2} : Set ℕ) ⊆ {m : ℕ | m < n ∧ IsPowerful m ∧ Nat.Prime (n - m)} := by
    intro x hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hle := Set.ncard_le_ncard hsub2 hfin
  rw [Set.ncard_pair hne] at hle
  exact hle

private lemma isPowerful_sq_mul_cube (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsPowerful (a ^ 2 * b ^ 3) := by
  refine ⟨Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb), fun p hp hdvd => ?_⟩
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h1) 2) _
  · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p (by omega : 2 ≤ 3)) (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h2) 3)) _
private lemma isPowerful_of_eq (m a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (heq : a ^ 2 * b ^ 3 = m) :
    IsPowerful m := heq ▸ isPowerful_sq_mul_cube a b ha hb

private lemma g1 : IsPowerful 1 ∧ 1 < 10405 := ⟨isPowerful_of_eq 1 1 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g4 : IsPowerful 4 ∧ 4 < 10405 := ⟨isPowerful_of_eq 4 2 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g8 : IsPowerful 8 ∧ 8 < 10405 := ⟨isPowerful_of_eq 8 1 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g9 : IsPowerful 9 ∧ 9 < 10405 := ⟨isPowerful_of_eq 9 3 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g16 : IsPowerful 16 ∧ 16 < 10405 := ⟨isPowerful_of_eq 16 4 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g25 : IsPowerful 25 ∧ 25 < 10405 := ⟨isPowerful_of_eq 25 5 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g27 : IsPowerful 27 ∧ 27 < 10405 := ⟨isPowerful_of_eq 27 1 3 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g32 : IsPowerful 32 ∧ 32 < 10405 := ⟨isPowerful_of_eq 32 2 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g36 : IsPowerful 36 ∧ 36 < 10405 := ⟨isPowerful_of_eq 36 6 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g49 : IsPowerful 49 ∧ 49 < 10405 := ⟨isPowerful_of_eq 49 7 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g64 : IsPowerful 64 ∧ 64 < 10405 := ⟨isPowerful_of_eq 64 8 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g72 : IsPowerful 72 ∧ 72 < 10405 := ⟨isPowerful_of_eq 72 3 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g81 : IsPowerful 81 ∧ 81 < 10405 := ⟨isPowerful_of_eq 81 9 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g100 : IsPowerful 100 ∧ 100 < 10405 := ⟨isPowerful_of_eq 100 10 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g108 : IsPowerful 108 ∧ 108 < 10405 := ⟨isPowerful_of_eq 108 2 3 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g121 : IsPowerful 121 ∧ 121 < 10405 := ⟨isPowerful_of_eq 121 11 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g125 : IsPowerful 125 ∧ 125 < 10405 := ⟨isPowerful_of_eq 125 1 5 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g128 : IsPowerful 128 ∧ 128 < 10405 := ⟨isPowerful_of_eq 128 4 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g144 : IsPowerful 144 ∧ 144 < 10405 := ⟨isPowerful_of_eq 144 12 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g169 : IsPowerful 169 ∧ 169 < 10405 := ⟨isPowerful_of_eq 169 13 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g196 : IsPowerful 196 ∧ 196 < 10405 := ⟨isPowerful_of_eq 196 14 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g200 : IsPowerful 200 ∧ 200 < 10405 := ⟨isPowerful_of_eq 200 5 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g216 : IsPowerful 216 ∧ 216 < 10405 := ⟨isPowerful_of_eq 216 1 6 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g225 : IsPowerful 225 ∧ 225 < 10405 := ⟨isPowerful_of_eq 225 15 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g243 : IsPowerful 243 ∧ 243 < 10405 := ⟨isPowerful_of_eq 243 3 3 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g256 : IsPowerful 256 ∧ 256 < 10405 := ⟨isPowerful_of_eq 256 16 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g288 : IsPowerful 288 ∧ 288 < 10405 := ⟨isPowerful_of_eq 288 6 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g289 : IsPowerful 289 ∧ 289 < 10405 := ⟨isPowerful_of_eq 289 17 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g324 : IsPowerful 324 ∧ 324 < 10405 := ⟨isPowerful_of_eq 324 18 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g343 : IsPowerful 343 ∧ 343 < 10405 := ⟨isPowerful_of_eq 343 1 7 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g361 : IsPowerful 361 ∧ 361 < 10405 := ⟨isPowerful_of_eq 361 19 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g392 : IsPowerful 392 ∧ 392 < 10405 := ⟨isPowerful_of_eq 392 7 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g400 : IsPowerful 400 ∧ 400 < 10405 := ⟨isPowerful_of_eq 400 20 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g432 : IsPowerful 432 ∧ 432 < 10405 := ⟨isPowerful_of_eq 432 4 3 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g441 : IsPowerful 441 ∧ 441 < 10405 := ⟨isPowerful_of_eq 441 21 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g484 : IsPowerful 484 ∧ 484 < 10405 := ⟨isPowerful_of_eq 484 22 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g500 : IsPowerful 500 ∧ 500 < 10405 := ⟨isPowerful_of_eq 500 2 5 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g512 : IsPowerful 512 ∧ 512 < 10405 := ⟨isPowerful_of_eq 512 8 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g529 : IsPowerful 529 ∧ 529 < 10405 := ⟨isPowerful_of_eq 529 23 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g576 : IsPowerful 576 ∧ 576 < 10405 := ⟨isPowerful_of_eq 576 24 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g625 : IsPowerful 625 ∧ 625 < 10405 := ⟨isPowerful_of_eq 625 25 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g675 : IsPowerful 675 ∧ 675 < 10405 := ⟨isPowerful_of_eq 675 5 3 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g676 : IsPowerful 676 ∧ 676 < 10405 := ⟨isPowerful_of_eq 676 26 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g729 : IsPowerful 729 ∧ 729 < 10405 := ⟨isPowerful_of_eq 729 27 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g841 : IsPowerful 841 ∧ 841 < 10405 := ⟨isPowerful_of_eq 841 29 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g864 : IsPowerful 864 ∧ 864 < 10405 := ⟨isPowerful_of_eq 864 2 6 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g900 : IsPowerful 900 ∧ 900 < 10405 := ⟨isPowerful_of_eq 900 30 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g961 : IsPowerful 961 ∧ 961 < 10405 := ⟨isPowerful_of_eq 961 31 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g968 : IsPowerful 968 ∧ 968 < 10405 := ⟨isPowerful_of_eq 968 11 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1089 : IsPowerful 1089 ∧ 1089 < 10405 := ⟨isPowerful_of_eq 1089 33 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1125 : IsPowerful 1125 ∧ 1125 < 10405 := ⟨isPowerful_of_eq 1125 3 5 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1225 : IsPowerful 1225 ∧ 1225 < 10405 := ⟨isPowerful_of_eq 1225 35 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1296 : IsPowerful 1296 ∧ 1296 < 10405 := ⟨isPowerful_of_eq 1296 36 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1323 : IsPowerful 1323 ∧ 1323 < 10405 := ⟨isPowerful_of_eq 1323 7 3 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1331 : IsPowerful 1331 ∧ 1331 < 10405 := ⟨isPowerful_of_eq 1331 1 11 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1352 : IsPowerful 1352 ∧ 1352 < 10405 := ⟨isPowerful_of_eq 1352 13 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1369 : IsPowerful 1369 ∧ 1369 < 10405 := ⟨isPowerful_of_eq 1369 37 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1521 : IsPowerful 1521 ∧ 1521 < 10405 := ⟨isPowerful_of_eq 1521 39 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1568 : IsPowerful 1568 ∧ 1568 < 10405 := ⟨isPowerful_of_eq 1568 14 2 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1681 : IsPowerful 1681 ∧ 1681 < 10405 := ⟨isPowerful_of_eq 1681 41 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g1849 : IsPowerful 1849 ∧ 1849 < 10405 := ⟨isPowerful_of_eq 1849 43 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g2025 : IsPowerful 2025 ∧ 2025 < 10405 := ⟨isPowerful_of_eq 2025 45 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g2187 : IsPowerful 2187 ∧ 2187 < 10405 := ⟨isPowerful_of_eq 2187 9 3 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g2197 : IsPowerful 2197 ∧ 2197 < 10405 := ⟨isPowerful_of_eq 2197 1 13 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g2209 : IsPowerful 2209 ∧ 2209 < 10405 := ⟨isPowerful_of_eq 2209 47 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g2601 : IsPowerful 2601 ∧ 2601 < 10405 := ⟨isPowerful_of_eq 2601 51 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩
private lemma g2809 : IsPowerful 2809 ∧ 2809 < 10405 := ⟨isPowerful_of_eq 2809 53 1 (by norm_num) (by norm_num) (by norm_num), by decide⟩

private lemma p8117 : Nat.Prime 8117 := by norm_num
private lemma p8233 : Nat.Prime 8233 := by norm_num
private lemma p8431 : Nat.Prime 8431 := by norm_num
private lemma p8831 : Nat.Prime 8831 := by norm_num
private lemma p8849 : Nat.Prime 8849 := by norm_num
private lemma p9001 : Nat.Prime 9001 := by norm_num
private lemma p9049 : Nat.Prime 9049 := by norm_num
private lemma p9091 : Nat.Prime 9091 := by norm_num
private lemma p9109 : Nat.Prime 9109 := by norm_num
private lemma p9151 : Nat.Prime 9151 := by norm_num
private lemma p9209 : Nat.Prime 9209 := by norm_num
private lemma p9239 : Nat.Prime 9239 := by norm_num
private lemma p9241 : Nat.Prime 9241 := by norm_num
private lemma p9293 : Nat.Prime 9293 := by norm_num
private lemma p9319 : Nat.Prime 9319 := by norm_num
private lemma p9343 : Nat.Prime 9343 := by norm_num
private lemma p9349 : Nat.Prime 9349 := by norm_num
private lemma p9433 : Nat.Prime 9433 := by norm_num
private lemma p9439 : Nat.Prime 9439 := by norm_num
private lemma p9463 : Nat.Prime 9463 := by norm_num
private lemma p9479 : Nat.Prime 9479 := by norm_num
private lemma p9497 : Nat.Prime 9497 := by norm_num
private lemma p9521 : Nat.Prime 9521 := by norm_num
private lemma p9601 : Nat.Prime 9601 := by norm_num
private lemma p9629 : Nat.Prime 9629 := by norm_num
private lemma p9661 : Nat.Prime 9661 := by norm_num
private lemma p9677 : Nat.Prime 9677 := by norm_num
private lemma p9679 : Nat.Prime 9679 := by norm_num
private lemma p9697 : Nat.Prime 9697 := by norm_num
private lemma p9719 : Nat.Prime 9719 := by norm_num
private lemma p9721 : Nat.Prime 9721 := by norm_num
private lemma p9739 : Nat.Prime 9739 := by norm_num
private lemma p9769 : Nat.Prime 9769 := by norm_num
private lemma p9791 : Nat.Prime 9791 := by norm_num
private lemma p9803 : Nat.Prime 9803 := by norm_num
private lemma p9817 : Nat.Prime 9817 := by norm_num
private lemma p9829 : Nat.Prime 9829 := by norm_num
private lemma p9859 : Nat.Prime 9859 := by norm_num
private lemma p9871 : Nat.Prime 9871 := by norm_num
private lemma p9901 : Nat.Prime 9901 := by norm_num
private lemma p9907 : Nat.Prime 9907 := by norm_num
private lemma p9929 : Nat.Prime 9929 := by norm_num
private lemma p9931 : Nat.Prime 9931 := by norm_num
private lemma p9941 : Nat.Prime 9941 := by norm_num
private lemma p9967 : Nat.Prime 9967 := by norm_num
private lemma p10009 : Nat.Prime 10009 := by norm_num
private lemma p10037 : Nat.Prime 10037 := by norm_num
private lemma p10061 : Nat.Prime 10061 := by norm_num
private lemma p10067 : Nat.Prime 10067 := by norm_num
private lemma p10079 : Nat.Prime 10079 := by norm_num
private lemma p10093 : Nat.Prime 10093 := by norm_num
private lemma p10099 : Nat.Prime 10099 := by norm_num
private lemma p10103 : Nat.Prime 10103 := by norm_num
private lemma p10111 : Nat.Prime 10111 := by norm_num
private lemma p10133 : Nat.Prime 10133 := by norm_num
private lemma p10139 : Nat.Prime 10139 := by norm_num
private lemma p10141 : Nat.Prime 10141 := by norm_num
private lemma p10151 : Nat.Prime 10151 := by norm_num
private lemma p10159 : Nat.Prime 10159 := by norm_num
private lemma p10163 : Nat.Prime 10163 := by norm_num
private lemma p10169 : Nat.Prime 10169 := by norm_num
private lemma p10177 : Nat.Prime 10177 := by norm_num
private lemma p10181 : Nat.Prime 10181 := by norm_num
private lemma p10193 : Nat.Prime 10193 := by norm_num
private lemma p10211 : Nat.Prime 10211 := by norm_num
private lemma p10223 : Nat.Prime 10223 := by norm_num
private lemma p10243 : Nat.Prime 10243 := by norm_num
private lemma p10247 : Nat.Prime 10247 := by norm_num
private lemma p10253 : Nat.Prime 10253 := by norm_num
private lemma p10259 : Nat.Prime 10259 := by norm_num
private lemma p10267 : Nat.Prime 10267 := by norm_num
private lemma p10271 : Nat.Prime 10271 := by norm_num
private lemma p10273 : Nat.Prime 10273 := by norm_num
private lemma p10289 : Nat.Prime 10289 := by norm_num
private lemma p10301 : Nat.Prime 10301 := by norm_num
private lemma p10303 : Nat.Prime 10303 := by norm_num
private lemma p10313 : Nat.Prime 10313 := by norm_num
private lemma p10321 : Nat.Prime 10321 := by norm_num
private lemma p10331 : Nat.Prime 10331 := by norm_num
private lemma p10333 : Nat.Prime 10333 := by norm_num
private lemma p10337 : Nat.Prime 10337 := by norm_num
private lemma p10343 : Nat.Prime 10343 := by norm_num
private lemma p10357 : Nat.Prime 10357 := by norm_num
private lemma p10369 : Nat.Prime 10369 := by norm_num
private lemma p10391 : Nat.Prime 10391 := by norm_num
private lemma p10399 : Nat.Prime 10399 := by norm_num
private lemma p10427 : Nat.Prime 10427 := by norm_num
private lemma p10429 : Nat.Prime 10429 := by norm_num
private lemma p10433 : Nat.Prime 10433 := by norm_num
private lemma p10453 : Nat.Prime 10453 := by norm_num
private lemma p10457 : Nat.Prime 10457 := by norm_num
private lemma p10459 : Nat.Prime 10459 := by norm_num
private lemma p10463 : Nat.Prime 10463 := by norm_num
private lemma p10477 : Nat.Prime 10477 := by norm_num
private lemma p10487 : Nat.Prime 10487 := by norm_num
private lemma p10499 : Nat.Prime 10499 := by norm_num
private lemma p10501 : Nat.Prime 10501 := by norm_num
private lemma p10513 : Nat.Prime 10513 := by norm_num
private lemma p10529 : Nat.Prime 10529 := by norm_num
private lemma p10531 : Nat.Prime 10531 := by norm_num
private lemma p10559 : Nat.Prime 10559 := by norm_num
private lemma p10567 : Nat.Prime 10567 := by norm_num
private lemma p10589 : Nat.Prime 10589 := by norm_num
private lemma p10597 : Nat.Prime 10597 := by norm_num
private lemma p10601 : Nat.Prime 10601 := by norm_num
private lemma p10607 : Nat.Prime 10607 := by norm_num
private lemma p10613 : Nat.Prime 10613 := by norm_num
private lemma p10627 : Nat.Prime 10627 := by norm_num
private lemma p10631 : Nat.Prime 10631 := by norm_num
private lemma p10639 : Nat.Prime 10639 := by norm_num
private lemma p10651 : Nat.Prime 10651 := by norm_num
private lemma p10657 : Nat.Prime 10657 := by norm_num
private lemma p10663 : Nat.Prime 10663 := by norm_num
private lemma p10667 : Nat.Prime 10667 := by norm_num
private lemma p10687 : Nat.Prime 10687 := by norm_num
private lemma p10691 : Nat.Prime 10691 := by norm_num
private lemma p10709 : Nat.Prime 10709 := by norm_num
private lemma p10711 : Nat.Prime 10711 := by norm_num
private lemma p10723 : Nat.Prime 10723 := by norm_num
private lemma p10729 : Nat.Prime 10729 := by norm_num
private lemma p10733 : Nat.Prime 10733 := by norm_num
private lemma p10739 : Nat.Prime 10739 := by norm_num
private lemma p10753 : Nat.Prime 10753 := by norm_num
private lemma p10771 : Nat.Prime 10771 := by norm_num
private lemma p10781 : Nat.Prime 10781 := by norm_num
private lemma p10789 : Nat.Prime 10789 := by norm_num
private lemma p10799 : Nat.Prime 10799 := by norm_num
private lemma p10831 : Nat.Prime 10831 := by norm_num
private lemma p10837 : Nat.Prime 10837 := by norm_num
private lemma p10847 : Nat.Prime 10847 := by norm_num
private lemma p10853 : Nat.Prime 10853 := by norm_num
private lemma p10859 : Nat.Prime 10859 := by norm_num
private lemma p10861 : Nat.Prime 10861 := by norm_num
private lemma p10867 : Nat.Prime 10867 := by norm_num
private lemma p10883 : Nat.Prime 10883 := by norm_num
private lemma p10889 : Nat.Prime 10889 := by norm_num
private lemma p10891 : Nat.Prime 10891 := by norm_num
private lemma p10903 : Nat.Prime 10903 := by norm_num
private lemma p10909 : Nat.Prime 10909 := by norm_num
private lemma p10937 : Nat.Prime 10937 := by norm_num
private lemma p10939 : Nat.Prime 10939 := by norm_num
private lemma p10949 : Nat.Prime 10949 := by norm_num
private lemma p10957 : Nat.Prime 10957 := by norm_num
private lemma p10973 : Nat.Prime 10973 := by norm_num
private lemma p10979 : Nat.Prime 10979 := by norm_num
private lemma p10987 : Nat.Prime 10987 := by norm_num
private lemma p10993 : Nat.Prime 10993 := by norm_num
private lemma p11003 : Nat.Prime 11003 := by norm_num
private lemma p11027 : Nat.Prime 11027 := by norm_num
private lemma p11047 : Nat.Prime 11047 := by norm_num
private lemma p11057 : Nat.Prime 11057 := by norm_num
private lemma p11059 : Nat.Prime 11059 := by norm_num
private lemma p11069 : Nat.Prime 11069 := by norm_num
private lemma p11071 : Nat.Prime 11071 := by norm_num
private lemma p11083 : Nat.Prime 11083 := by norm_num
private lemma p11087 : Nat.Prime 11087 := by norm_num
private lemma p11093 : Nat.Prime 11093 := by norm_num
private lemma p11113 : Nat.Prime 11113 := by norm_num
private lemma p11117 : Nat.Prime 11117 := by norm_num
private lemma p11119 : Nat.Prime 11119 := by norm_num
private lemma p11131 : Nat.Prime 11131 := by norm_num
private lemma p11149 : Nat.Prime 11149 := by norm_num
private lemma p11159 : Nat.Prime 11159 := by norm_num
private lemma p11161 : Nat.Prime 11161 := by norm_num
private lemma p11171 : Nat.Prime 11171 := by norm_num
private lemma p11173 : Nat.Prime 11173 := by norm_num
private lemma p11177 : Nat.Prime 11177 := by norm_num
private lemma p11197 : Nat.Prime 11197 := by norm_num
private lemma p11213 : Nat.Prime 11213 := by norm_num
private lemma p11239 : Nat.Prime 11239 := by norm_num
private lemma p11243 : Nat.Prime 11243 := by norm_num
private lemma p11251 : Nat.Prime 11251 := by norm_num
private lemma p11257 : Nat.Prime 11257 := by norm_num
private lemma p11261 : Nat.Prime 11261 := by norm_num
private lemma p11273 : Nat.Prime 11273 := by norm_num
private lemma p11279 : Nat.Prime 11279 := by norm_num
private lemma p11287 : Nat.Prime 11287 := by norm_num
private lemma p11299 : Nat.Prime 11299 := by norm_num
private lemma p11311 : Nat.Prime 11311 := by norm_num
private lemma p11317 : Nat.Prime 11317 := by norm_num
private lemma p11321 : Nat.Prime 11321 := by norm_num
private lemma p11329 : Nat.Prime 11329 := by norm_num
private lemma p11351 : Nat.Prime 11351 := by norm_num
private lemma p11353 : Nat.Prime 11353 := by norm_num
private lemma p11369 : Nat.Prime 11369 := by norm_num
private lemma p11383 : Nat.Prime 11383 := by norm_num
private lemma p11393 : Nat.Prime 11393 := by norm_num
private lemma p11399 : Nat.Prime 11399 := by norm_num
private lemma p11411 : Nat.Prime 11411 := by norm_num
private lemma p11423 : Nat.Prime 11423 := by norm_num
private lemma p11437 : Nat.Prime 11437 := by norm_num
private lemma p11443 : Nat.Prime 11443 := by norm_num
private lemma p11447 : Nat.Prime 11447 := by norm_num
private lemma p11467 : Nat.Prime 11467 := by norm_num
private lemma p11471 : Nat.Prime 11471 := by norm_num
private lemma p11483 : Nat.Prime 11483 := by norm_num
private lemma p11489 : Nat.Prime 11489 := by norm_num
private lemma p11491 : Nat.Prime 11491 := by norm_num
private lemma p11497 : Nat.Prime 11497 := by norm_num
private lemma p11503 : Nat.Prime 11503 := by norm_num
private lemma p11519 : Nat.Prime 11519 := by norm_num
private lemma p11527 : Nat.Prime 11527 := by norm_num
private lemma p11549 : Nat.Prime 11549 := by norm_num
private lemma p11551 : Nat.Prime 11551 := by norm_num
private lemma p11579 : Nat.Prime 11579 := by norm_num
private lemma p11587 : Nat.Prime 11587 := by norm_num
private lemma p11593 : Nat.Prime 11593 := by norm_num
private lemma p11597 : Nat.Prime 11597 := by norm_num
private lemma p11617 : Nat.Prime 11617 := by norm_num
private lemma p11621 : Nat.Prime 11621 := by norm_num
private lemma p11633 : Nat.Prime 11633 := by norm_num
private lemma p11657 : Nat.Prime 11657 := by norm_num
private lemma p11677 : Nat.Prime 11677 := by norm_num
private lemma p11681 : Nat.Prime 11681 := by norm_num
private lemma p11689 : Nat.Prime 11689 := by norm_num
private lemma p11699 : Nat.Prime 11699 := by norm_num
private lemma p11701 : Nat.Prime 11701 := by norm_num
private lemma p11717 : Nat.Prime 11717 := by norm_num
private lemma p11719 : Nat.Prime 11719 := by norm_num
private lemma p11731 : Nat.Prime 11731 := by norm_num
private lemma p11743 : Nat.Prime 11743 := by norm_num
private lemma p11777 : Nat.Prime 11777 := by norm_num
private lemma p11779 : Nat.Prime 11779 := by norm_num
private lemma p11783 : Nat.Prime 11783 := by norm_num
private lemma p11789 : Nat.Prime 11789 := by norm_num
private lemma p11801 : Nat.Prime 11801 := by norm_num
private lemma p11807 : Nat.Prime 11807 := by norm_num
private lemma p11813 : Nat.Prime 11813 := by norm_num
private lemma p11821 : Nat.Prime 11821 := by norm_num
private lemma p11827 : Nat.Prime 11827 := by norm_num
private lemma p11831 : Nat.Prime 11831 := by norm_num
private lemma p11833 : Nat.Prime 11833 := by norm_num
private lemma p11839 : Nat.Prime 11839 := by norm_num
private lemma p11863 : Nat.Prime 11863 := by norm_num
private lemma p11867 : Nat.Prime 11867 := by norm_num
private lemma p11887 : Nat.Prime 11887 := by norm_num
private lemma p11897 : Nat.Prime 11897 := by norm_num
private lemma p11903 : Nat.Prime 11903 := by norm_num
private lemma p11909 : Nat.Prime 11909 := by norm_num
private lemma p11923 : Nat.Prime 11923 := by norm_num
private lemma p11927 : Nat.Prime 11927 := by norm_num
private lemma p11933 : Nat.Prime 11933 := by norm_num
private lemma p11939 : Nat.Prime 11939 := by norm_num
private lemma p11941 : Nat.Prime 11941 := by norm_num
private lemma p11953 : Nat.Prime 11953 := by norm_num
private lemma p11959 : Nat.Prime 11959 := by norm_num
private lemma p11969 : Nat.Prime 11969 := by norm_num
private lemma p11971 : Nat.Prime 11971 := by norm_num
private lemma p11981 : Nat.Prime 11981 := by norm_num
private lemma p11987 : Nat.Prime 11987 := by norm_num

private lemma L {n n0 m1 m2 p1 p2 : ℕ} (hle : 10405 ≤ n) (heq : n = n0)
    (hm1 : IsPowerful m1 ∧ m1 < 10405) (hm2 : IsPowerful m2 ∧ m2 < 10405)
    (hne : m1 ≠ m2) (hp1 : Nat.Prime p1) (he1 : n0 - m1 = p1)
    (hp2 : Nat.Prime p2) (he2 : n0 - m2 = p2) : 2 ≤ a133364 n :=
  two_le_a133364_of_exists n m1 m2 hne ⟨lt_of_lt_of_le hm1.2 hle, hm1.1, by rw [heq, he1]; exact hp1⟩ ⟨lt_of_lt_of_le hm2.2 hle, hm2.1, by rw [heq, he2]; exact hp2⟩

private lemma c0 (n : ℕ) (hge : 10405 ≤ n) (l0 : 10405 ≤ n) (r0 : n < 10505) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 10455 with r1 | l1
  · rcases Nat.lt_or_ge n 10430 with r2 | l2
    · rcases Nat.lt_or_ge n 10418 with r3 | l3
      · rcases Nat.lt_or_ge n 10412 with r4 | l4
        · rcases Nat.lt_or_ge n 10409 with r5 | l5
          · rcases Nat.lt_or_ge n 10407 with r6 | l6
            · rcases Nat.lt_or_ge n 10406 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g36 g72 (by decide) p10369 rfl p10333 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g225 (by decide) p10357 rfl p10181 rfl
            · rcases Nat.lt_or_ge n 10408 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g8 g16 (by decide) p10399 rfl p10391 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g9 g441 (by decide) p10399 rfl p9967 rfl
          · rcases Nat.lt_or_ge n 10411 with r6 | l6
            · rcases Nat.lt_or_ge n 10410 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g72 g108 (by decide) p10337 rfl p10301 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g343 (by decide) p10289 rfl p10067 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g108 g144 (by decide) p10303 rfl p10267 rfl
        · rcases Nat.lt_or_ge n 10415 with r5 | l5
          · rcases Nat.lt_or_ge n 10414 with r6 | l6
            · rcases Nat.lt_or_ge n 10413 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g81 g169 (by decide) p10331 rfl p10243 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g100 g484 (by decide) p10313 rfl p9929 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g81 g125 (by decide) p10333 rfl p10289 rfl
          · rcases Nat.lt_or_ge n 10417 with r6 | l6
            · rcases Nat.lt_or_ge n 10416 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g72 (by decide) p10399 rfl p10343 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g169 (by decide) p10391 rfl p10247 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g128 g144 (by decide) p10289 rfl p10273 rfl
      · rcases Nat.lt_or_ge n 10424 with r4 | l4
        · rcases Nat.lt_or_ge n 10421 with r5 | l5
          · rcases Nat.lt_or_ge n 10420 with r6 | l6
            · rcases Nat.lt_or_ge n 10419 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g27 g49 (by decide) p10391 rfl p10369 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g196 g256 (by decide) p10223 rfl p10163 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g243 g2187 (by decide) p10177 rfl p8233 rfl
          · rcases Nat.lt_or_ge n 10423 with r6 | l6
            · rcases Nat.lt_or_ge n 10422 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g64 g100 (by decide) p10357 rfl p10321 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g169 (by decide) p10301 rfl p10253 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g32 g200 (by decide) p10391 rfl p10223 rfl
        · rcases Nat.lt_or_ge n 10427 with r5 | l5
          · rcases Nat.lt_or_ge n 10426 with r6 | l6
            · rcases Nat.lt_or_ge n 10425 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g81 (by decide) p10399 rfl p10343 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g256 g484 (by decide) p10169 rfl p9941 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g125 (by decide) p10399 rfl p10301 rfl
          · rcases Nat.lt_or_ge n 10429 with r6 | l6
            · rcases Nat.lt_or_ge n 10428 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g36 g216 (by decide) p10391 rfl p10211 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g125 (by decide) p10427 rfl p10303 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g72 g108 (by decide) p10357 rfl p10321 rfl
    · rcases Nat.lt_or_ge n 10443 with r3 | l3
      · rcases Nat.lt_or_ge n 10437 with r4 | l4
        · rcases Nat.lt_or_ge n 10434 with r5 | l5
          · rcases Nat.lt_or_ge n 10432 with r6 | l6
            · rcases Nat.lt_or_ge n 10431 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g1 g289 (by decide) p10429 rfl p10141 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g32 (by decide) p10427 rfl p10399 rfl
            · rcases Nat.lt_or_ge n 10433 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g1089 g1323 (by decide) p9343 rfl p9109 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g4 g64 (by decide) p10429 rfl p10369 rfl
          · rcases Nat.lt_or_ge n 10436 with r6 | l6
            · rcases Nat.lt_or_ge n 10435 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g121 (by decide) p10433 rfl p10313 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g36 (by decide) p10427 rfl p10399 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g169 (by decide) p10427 rfl p10267 rfl
        · rcases Nat.lt_or_ge n 10440 with r5 | l5
          · rcases Nat.lt_or_ge n 10439 with r6 | l6
            · rcases Nat.lt_or_ge n 10438 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g4 g8 (by decide) p10433 rfl p10429 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g81 (by decide) p10429 rfl p10357 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g108 g196 (by decide) p10331 rfl p10243 rfl
          · rcases Nat.lt_or_ge n 10442 with r6 | l6
            · rcases Nat.lt_or_ge n 10441 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g49 g169 (by decide) p10391 rfl p10271 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g72 (by decide) p10433 rfl p10369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g9 g121 (by decide) p10433 rfl p10321 rfl
      · rcases Nat.lt_or_ge n 10449 with r4 | l4
        · rcases Nat.lt_or_ge n 10446 with r5 | l5
          · rcases Nat.lt_or_ge n 10445 with r6 | l6
            · rcases Nat.lt_or_ge n 10444 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g16 g100 (by decide) p10427 rfl p10343 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g675 g1125 (by decide) p9769 rfl p9319 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g108 (by decide) p10429 rfl p10337 rfl
          · rcases Nat.lt_or_ge n 10448 with r6 | l6
            · rcases Nat.lt_or_ge n 10447 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g125 g343 (by decide) p10321 rfl p10103 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g144 g200 (by decide) p10303 rfl p10247 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g49 g225 (by decide) p10399 rfl p10223 rfl
        · rcases Nat.lt_or_ge n 10452 with r5 | l5
          · rcases Nat.lt_or_ge n 10451 with r6 | l6
            · rcases Nat.lt_or_ge n 10450 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g16 g128 (by decide) p10433 rfl p10321 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g81 g441 (by decide) p10369 rfl p10009 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g108 g288 (by decide) p10343 rfl p10163 rfl
          · rcases Nat.lt_or_ge n 10454 with r6 | l6
            · rcases Nat.lt_or_ge n 10453 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g121 (by decide) p10427 rfl p10331 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g200 g392 (by decide) p10253 rfl p10061 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g1 g25 (by decide) p10453 rfl p10429 rfl
  · rcases Nat.lt_or_ge n 10480 with r2 | l2
    · rcases Nat.lt_or_ge n 10468 with r3 | l3
      · rcases Nat.lt_or_ge n 10462 with r4 | l4
        · rcases Nat.lt_or_ge n 10459 with r5 | l5
          · rcases Nat.lt_or_ge n 10457 with r6 | l6
            · rcases Nat.lt_or_ge n 10456 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g64 g196 (by decide) p10391 rfl p10259 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g125 (by decide) p10429 rfl p10331 rfl
            · rcases Nat.lt_or_ge n 10458 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g4 g100 (by decide) p10453 rfl p10357 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g1 g25 (by decide) p10457 rfl p10433 rfl
          · rcases Nat.lt_or_ge n 10461 with r6 | l6
            · rcases Nat.lt_or_ge n 10460 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g128 (by decide) p10427 rfl p10331 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g27 (by decide) p10459 rfl p10433 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g8 (by decide) p10457 rfl p10453 rfl
        · rcases Nat.lt_or_ge n 10465 with r5 | l5
          · rcases Nat.lt_or_ge n 10464 with r6 | l6
            · rcases Nat.lt_or_ge n 10463 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g9 g125 (by decide) p10453 rfl p10337 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g36 (by decide) p10459 rfl p10427 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g121 (by decide) p10463 rfl p10343 rfl
          · rcases Nat.lt_or_ge n 10467 with r6 | l6
            · rcases Nat.lt_or_ge n 10466 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g32 (by decide) p10457 rfl p10433 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g243 (by decide) p10457 rfl p10223 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g4 g8 (by decide) p10463 rfl p10459 rfl
      · rcases Nat.lt_or_ge n 10474 with r4 | l4
        · rcases Nat.lt_or_ge n 10471 with r5 | l5
          · rcases Nat.lt_or_ge n 10470 with r6 | l6
            · rcases Nat.lt_or_ge n 10469 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g9 g125 (by decide) p10459 rfl p10343 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g36 (by decide) p10453 rfl p10433 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g169 g289 (by decide) p10301 rfl p10181 rfl
          · rcases Nat.lt_or_ge n 10473 with r6 | l6
            · rcases Nat.lt_or_ge n 10472 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g72 (by decide) p10463 rfl p10399 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g81 (by decide) p10463 rfl p10391 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g16 g200 (by decide) p10457 rfl p10273 rfl
        · rcases Nat.lt_or_ge n 10477 with r5 | l5
          · rcases Nat.lt_or_ge n 10476 with r6 | l6
            · rcases Nat.lt_or_ge n 10475 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1125 g1323 (by decide) p9349 rfl p9151 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g144 (by decide) p10459 rfl p10331 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g49 g343 (by decide) p10427 rfl p10133 rfl
          · rcases Nat.lt_or_ge n 10479 with r6 | l6
            · rcases Nat.lt_or_ge n 10478 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g108 g144 (by decide) p10369 rfl p10333 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p10477 rfl p10453 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g16 g256 (by decide) p10463 rfl p10223 rfl
    · rcases Nat.lt_or_ge n 10493 with r3 | l3
      · rcases Nat.lt_or_ge n 10487 with r4 | l4
        · rcases Nat.lt_or_ge n 10484 with r5 | l5
          · rcases Nat.lt_or_ge n 10482 with r6 | l6
            · rcases Nat.lt_or_ge n 10481 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g27 g81 (by decide) p10453 rfl p10399 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g144 (by decide) p10477 rfl p10337 rfl
            · rcases Nat.lt_or_ge n 10483 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g25 g49 (by decide) p10457 rfl p10433 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g216 g324 (by decide) p10267 rfl p10159 rfl
          · rcases Nat.lt_or_ge n 10486 with r6 | l6
            · rcases Nat.lt_or_ge n 10485 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g27 (by decide) p10459 rfl p10457 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g32 (by decide) p10477 rfl p10453 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g27 (by decide) p10477 rfl p10459 rfl
        · rcases Nat.lt_or_ge n 10490 with r5 | l5
          · rcases Nat.lt_or_ge n 10489 with r6 | l6
            · rcases Nat.lt_or_ge n 10488 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g144 g216 (by decide) p10343 rfl p10271 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p10487 rfl p10463 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g32 g36 (by decide) p10457 rfl p10453 rfl
          · rcases Nat.lt_or_ge n 10492 with r6 | l6
            · rcases Nat.lt_or_ge n 10491 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g121 (by decide) p10463 rfl p10369 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g32 (by decide) p10487 rfl p10459 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g225 g675 (by decide) p10267 rfl p9817 rfl
      · rcases Nat.lt_or_ge n 10499 with r4 | l4
        · rcases Nat.lt_or_ge n 10496 with r5 | l5
          · rcases Nat.lt_or_ge n 10495 with r6 | l6
            · rcases Nat.lt_or_ge n 10494 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g16 g36 (by decide) p10477 rfl p10457 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g343 (by decide) p10369 rfl p10151 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g32 (by decide) p10487 rfl p10463 rfl
          · rcases Nat.lt_or_ge n 10498 with r6 | l6
            · rcases Nat.lt_or_ge n 10497 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g225 (by decide) p10487 rfl p10271 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g128 (by decide) p10433 rfl p10369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g225 g729 (by decide) p10273 rfl p9769 rfl
        · rcases Nat.lt_or_ge n 10502 with r5 | l5
          · rcases Nat.lt_or_ge n 10501 with r6 | l6
            · rcases Nat.lt_or_ge n 10500 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g36 g72 (by decide) p10463 rfl p10427 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g169 (by decide) p10499 rfl p10331 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g72 g144 (by decide) p10429 rfl p10357 rfl
          · rcases Nat.lt_or_ge n 10504 with r6 | l6
            · rcases Nat.lt_or_ge n 10503 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g25 (by decide) p10501 rfl p10477 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p10499 rfl p10487 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g27 g675 (by decide) p10477 rfl p9829 rfl

private lemma c1 (n : ℕ) (hge : 10405 ≤ n) (l0 : 10505 ≤ n) (r0 : n < 10605) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 10555 with r1 | l1
  · rcases Nat.lt_or_ge n 10530 with r2 | l2
    · rcases Nat.lt_or_ge n 10518 with r3 | l3
      · rcases Nat.lt_or_ge n 10512 with r4 | l4
        · rcases Nat.lt_or_ge n 10509 with r5 | l5
          · rcases Nat.lt_or_ge n 10507 with r6 | l6
            · rcases Nat.lt_or_ge n 10506 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g4 g72 (by decide) p10501 rfl p10433 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g169 (by decide) p10457 rfl p10337 rfl
            · rcases Nat.lt_or_ge n 10508 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g8 g108 (by decide) p10499 rfl p10399 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g9 g49 (by decide) p10499 rfl p10459 rfl
          · rcases Nat.lt_or_ge n 10511 with r6 | l6
            · rcases Nat.lt_or_ge n 10510 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g32 (by decide) p10501 rfl p10477 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g81 (by decide) p10501 rfl p10429 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g288 g400 (by decide) p10223 rfl p10111 rfl
        · rcases Nat.lt_or_ge n 10515 with r5 | l5
          · rcases Nat.lt_or_ge n 10514 with r6 | l6
            · rcases Nat.lt_or_ge n 10513 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g49 (by decide) p10487 rfl p10463 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g144 (by decide) p10477 rfl p10369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g27 (by decide) p10513 rfl p10487 rfl
          · rcases Nat.lt_or_ge n 10517 with r6 | l6
            · rcases Nat.lt_or_ge n 10516 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g256 (by decide) p10499 rfl p10259 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g243 (by decide) p10391 rfl p10273 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g4 g16 (by decide) p10513 rfl p10501 rfl
      · rcases Nat.lt_or_ge n 10524 with r4 | l4
        · rcases Nat.lt_or_ge n 10521 with r5 | l5
          · rcases Nat.lt_or_ge n 10520 with r6 | l6
            · rcases Nat.lt_or_ge n 10519 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g841 g1225 (by decide) p9677 rfl p9293 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g128 (by decide) p10487 rfl p10391 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g121 g343 (by decide) p10399 rfl p10177 rfl
          · rcases Nat.lt_or_ge n 10523 with r6 | l6
            · rcases Nat.lt_or_ge n 10522 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g64 (by decide) p10513 rfl p10457 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g1089 (by decide) p10513 rfl p9433 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g36 g64 (by decide) p10487 rfl p10459 rfl
        · rcases Nat.lt_or_ge n 10527 with r5 | l5
          · rcases Nat.lt_or_ge n 10526 with r6 | l6
            · rcases Nat.lt_or_ge n 10525 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g125 (by decide) p10499 rfl p10399 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g392 (by decide) p10453 rfl p10133 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g27 (by decide) p10501 rfl p10499 rfl
          · rcases Nat.lt_or_ge n 10529 with r6 | l6
            · rcases Nat.lt_or_ge n 10528 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g64 g100 (by decide) p10463 rfl p10427 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g225 (by decide) p10501 rfl p10303 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g16 g72 (by decide) p10513 rfl p10457 rfl
    · rcases Nat.lt_or_ge n 10543 with r3 | l3
      · rcases Nat.lt_or_ge n 10537 with r4 | l4
        · rcases Nat.lt_or_ge n 10534 with r5 | l5
          · rcases Nat.lt_or_ge n 10532 with r6 | l6
            · rcases Nat.lt_or_ge n 10531 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g1 g361 (by decide) p10529 rfl p10169 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g72 (by decide) p10499 rfl p10459 rfl
            · rcases Nat.lt_or_ge n 10533 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g1 g243 (by decide) p10531 rfl p10289 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g4 g32 (by decide) p10529 rfl p10501 rfl
          · rcases Nat.lt_or_ge n 10536 with r6 | l6
            · rcases Nat.lt_or_ge n 10535 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g441 (by decide) p10453 rfl p10093 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g36 (by decide) p10531 rfl p10499 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g49 g289 (by decide) p10487 rfl p10247 rfl
        · rcases Nat.lt_or_ge n 10540 with r5 | l5
          · rcases Nat.lt_or_ge n 10539 with r6 | l6
            · rcases Nat.lt_or_ge n 10538 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g36 (by decide) p10529 rfl p10501 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g25 (by decide) p10529 rfl p10513 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g196 (by decide) p10531 rfl p10343 rfl
          · rcases Nat.lt_or_ge n 10542 with r6 | l6
            · rcases Nat.lt_or_ge n 10541 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g27 (by decide) p10531 rfl p10513 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g108 (by decide) p10477 rfl p10433 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g289 g361 (by decide) p10253 rfl p10181 rfl
      · rcases Nat.lt_or_ge n 10549 with r4 | l4
        · rcases Nat.lt_or_ge n 10546 with r5 | l5
          · rcases Nat.lt_or_ge n 10545 with r6 | l6
            · rcases Nat.lt_or_ge n 10544 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g144 g200 (by decide) p10399 rfl p10343 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g81 g243 (by decide) p10463 rfl p10301 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g32 (by decide) p10529 rfl p10513 rfl
          · rcases Nat.lt_or_ge n 10548 with r6 | l6
            · rcases Nat.lt_or_ge n 10547 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g225 g243 (by decide) p10321 rfl p10303 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g216 (by decide) p10531 rfl p10331 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g49 g121 (by decide) p10499 rfl p10427 rfl
        · rcases Nat.lt_or_ge n 10552 with r5 | l5
          · rcases Nat.lt_or_ge n 10551 with r6 | l6
            · rcases Nat.lt_or_ge n 10550 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g36 g72 (by decide) p10513 rfl p10477 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g121 (by decide) p10501 rfl p10429 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g64 g392 (by decide) p10487 rfl p10159 rfl
          · rcases Nat.lt_or_ge n 10554 with r6 | l6
            · rcases Nat.lt_or_ge n 10553 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g125 g441 (by decide) p10427 rfl p10111 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g100 g196 (by decide) p10453 rfl p10357 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g25 g121 (by decide) p10529 rfl p10433 rfl
  · rcases Nat.lt_or_ge n 10580 with r2 | l2
    · rcases Nat.lt_or_ge n 10568 with r3 | l3
      · rcases Nat.lt_or_ge n 10562 with r4 | l4
        · rcases Nat.lt_or_ge n 10559 with r5 | l5
          · rcases Nat.lt_or_ge n 10557 with r6 | l6
            · rcases Nat.lt_or_ge n 10556 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g128 g288 (by decide) p10427 rfl p10267 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g27 (by decide) p10531 rfl p10529 rfl
            · rcases Nat.lt_or_ge n 10558 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g100 g128 (by decide) p10457 rfl p10429 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g27 g81 (by decide) p10531 rfl p10477 rfl
          · rcases Nat.lt_or_ge n 10561 with r6 | l6
            · rcases Nat.lt_or_ge n 10560 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g72 g100 (by decide) p10487 rfl p10459 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g169 (by decide) p10559 rfl p10391 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g32 g108 (by decide) p10529 rfl p10453 rfl
        · rcases Nat.lt_or_ge n 10565 with r5 | l5
          · rcases Nat.lt_or_ge n 10564 with r6 | l6
            · rcases Nat.lt_or_ge n 10563 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g49 g225 (by decide) p10513 rfl p10337 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g32 (by decide) p10559 rfl p10531 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g243 g1125 (by decide) p10321 rfl p9439 rfl
          · rcases Nat.lt_or_ge n 10567 with r6 | l6
            · rcases Nat.lt_or_ge n 10566 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g36 g64 (by decide) p10529 rfl p10501 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g343 g529 (by decide) p10223 rfl p10037 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g8 g36 (by decide) p10559 rfl p10531 rfl
      · rcases Nat.lt_or_ge n 10574 with r4 | l4
        · rcases Nat.lt_or_ge n 10571 with r5 | l5
          · rcases Nat.lt_or_ge n 10570 with r6 | l6
            · rcases Nat.lt_or_ge n 10569 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g1 g9 (by decide) p10567 rfl p10559 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g200 g256 (by decide) p10369 rfl p10313 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1331 g1521 (by decide) p9239 rfl p9049 rfl
          · rcases Nat.lt_or_ge n 10573 with r6 | l6
            · rcases Nat.lt_or_ge n 10572 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g72 (by decide) p10567 rfl p10499 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g361 g1331 (by decide) p10211 rfl p9241 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g72 g144 (by decide) p10501 rfl p10429 rfl
        · rcases Nat.lt_or_ge n 10577 with r5 | l5
          · rcases Nat.lt_or_ge n 10576 with r6 | l6
            · rcases Nat.lt_or_ge n 10575 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g121 g243 (by decide) p10453 rfl p10331 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g16 (by decide) p10567 rfl p10559 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g243 (by decide) p10567 rfl p10333 rfl
          · rcases Nat.lt_or_ge n 10579 with r6 | l6
            · rcases Nat.lt_or_ge n 10578 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g64 g100 (by decide) p10513 rfl p10477 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g121 (by decide) p10529 rfl p10457 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g500 g512 (by decide) p10079 rfl p10067 rfl
    · rcases Nat.lt_or_ge n 10593 with r3 | l3
      · rcases Nat.lt_or_ge n 10587 with r4 | l4
        · rcases Nat.lt_or_ge n 10584 with r5 | l5
          · rcases Nat.lt_or_ge n 10582 with r6 | l6
            · rcases Nat.lt_or_ge n 10581 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g49 g81 (by decide) p10531 rfl p10499 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g128 g400 (by decide) p10453 rfl p10181 rfl
            · rcases Nat.lt_or_ge n 10583 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g81 g125 (by decide) p10501 rfl p10457 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g16 g324 (by decide) p10567 rfl p10259 rfl
          · rcases Nat.lt_or_ge n 10586 with r6 | l6
            · rcases Nat.lt_or_ge n 10585 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g121 (by decide) p10559 rfl p10463 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g108 (by decide) p10513 rfl p10477 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g27 g243 (by decide) p10559 rfl p10343 rfl
        · rcases Nat.lt_or_ge n 10590 with r5 | l5
          · rcases Nat.lt_or_ge n 10589 with r6 | l6
            · rcases Nat.lt_or_ge n 10588 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g100 g128 (by decide) p10487 rfl p10459 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g729 (by decide) p10463 rfl p9859 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g256 g288 (by decide) p10333 rfl p10301 rfl
          · rcases Nat.lt_or_ge n 10592 with r6 | l6
            · rcases Nat.lt_or_ge n 10591 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g289 (by decide) p10589 rfl p10301 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g128 (by decide) p10559 rfl p10463 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g25 g289 (by decide) p10567 rfl p10303 rfl
      · rcases Nat.lt_or_ge n 10599 with r4 | l4
        · rcases Nat.lt_or_ge n 10596 with r5 | l5
          · rcases Nat.lt_or_ge n 10595 with r6 | l6
            · rcases Nat.lt_or_ge n 10594 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g64 (by decide) p10589 rfl p10529 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p10567 rfl p10513 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g36 g64 (by decide) p10559 rfl p10531 rfl
          · rcases Nat.lt_or_ge n 10598 with r6 | l6
            · rcases Nat.lt_or_ge n 10597 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g169 g343 (by decide) p10427 rfl p10253 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g144 (by decide) p10589 rfl p10453 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g9 (by decide) p10597 rfl p10589 rfl
        · rcases Nat.lt_or_ge n 10602 with r5 | l5
          · rcases Nat.lt_or_ge n 10601 with r6 | l6
            · rcases Nat.lt_or_ge n 10600 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g32 g100 (by decide) p10567 rfl p10499 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g243 g441 (by decide) p10357 rfl p10159 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g72 (by decide) p10597 rfl p10529 rfl
          · rcases Nat.lt_or_ge n 10604 with r6 | l6
            · rcases Nat.lt_or_ge n 10603 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g125 (by decide) p10601 rfl p10477 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g72 (by decide) p10567 rfl p10531 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g361 g441 (by decide) p10243 rfl p10163 rfl

private lemma c2 (n : ℕ) (hge : 10405 ≤ n) (l0 : 10605 ≤ n) (r0 : n < 10705) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 10655 with r1 | l1
  · rcases Nat.lt_or_ge n 10630 with r2 | l2
    · rcases Nat.lt_or_ge n 10618 with r3 | l3
      · rcases Nat.lt_or_ge n 10612 with r4 | l4
        · rcases Nat.lt_or_ge n 10609 with r5 | l5
          · rcases Nat.lt_or_ge n 10607 with r6 | l6
            · rcases Nat.lt_or_ge n 10606 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g4 g8 (by decide) p10601 rfl p10597 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g675 (by decide) p10597 rfl p9931 rfl
            · rcases Nat.lt_or_ge n 10608 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g108 g144 (by decide) p10499 rfl p10463 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g1 g49 (by decide) p10607 rfl p10559 rfl
          · rcases Nat.lt_or_ge n 10611 with r6 | l6
            · rcases Nat.lt_or_ge n 10610 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g108 (by decide) p10601 rfl p10501 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g81 (by decide) p10601 rfl p10529 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g400 (by decide) p10607 rfl p10211 rfl
        · rcases Nat.lt_or_ge n 10615 with r5 | l5
          · rcases Nat.lt_or_ge n 10614 with r6 | l6
            · rcases Nat.lt_or_ge n 10613 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g81 g125 (by decide) p10531 rfl p10487 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g100 (by decide) p10597 rfl p10513 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g25 (by decide) p10613 rfl p10589 rfl
          · rcases Nat.lt_or_ge n 10617 with r6 | l6
            · rcases Nat.lt_or_ge n 10616 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g128 (by decide) p10607 rfl p10487 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p10607 rfl p10589 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g4 g16 (by decide) p10613 rfl p10601 rfl
      · rcases Nat.lt_or_ge n 10624 with r4 | l4
        · rcases Nat.lt_or_ge n 10621 with r5 | l5
          · rcases Nat.lt_or_ge n 10620 with r6 | l6
            · rcases Nat.lt_or_ge n 10619 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g441 g2187 (by decide) p10177 rfl p8431 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g288 g900 (by decide) p10331 rfl p9719 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g121 g289 (by decide) p10499 rfl p10331 rfl
          · rcases Nat.lt_or_ge n 10623 with r6 | l6
            · rcases Nat.lt_or_ge n 10622 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g32 (by decide) p10613 rfl p10589 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g25 (by decide) p10613 rfl p10597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g16 g64 (by decide) p10607 rfl p10559 rfl
        · rcases Nat.lt_or_ge n 10627 with r5 | l5
          · rcases Nat.lt_or_ge n 10626 with r6 | l6
            · rcases Nat.lt_or_ge n 10625 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g27 g125 (by decide) p10597 rfl p10499 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g196 (by decide) p10589 rfl p10429 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g125 (by decide) p10601 rfl p10501 rfl
          · rcases Nat.lt_or_ge n 10629 with r6 | l6
            · rcases Nat.lt_or_ge n 10628 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g128 g200 (by decide) p10499 rfl p10427 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g27 (by decide) p10627 rfl p10601 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g16 g32 (by decide) p10613 rfl p10597 rfl
    · rcases Nat.lt_or_ge n 10643 with r3 | l3
      · rcases Nat.lt_or_ge n 10637 with r4 | l4
        · rcases Nat.lt_or_ge n 10634 with r5 | l5
          · rcases Nat.lt_or_ge n 10632 with r6 | l6
            · rcases Nat.lt_or_ge n 10631 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g729 g1521 (by decide) p9901 rfl p9109 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g64 (by decide) p10627 rfl p10567 rfl
            · rcases Nat.lt_or_ge n 10633 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g1 g25 (by decide) p10631 rfl p10607 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g32 g36 (by decide) p10601 rfl p10597 rfl
          · rcases Nat.lt_or_ge n 10636 with r6 | l6
            · rcases Nat.lt_or_ge n 10635 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g121 (by decide) p10607 rfl p10513 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g8 (by decide) p10631 rfl p10627 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g729 (by decide) p10627 rfl p9907 rfl
        · rcases Nat.lt_or_ge n 10640 with r5 | l5
          · rcases Nat.lt_or_ge n 10639 with r6 | l6
            · rcases Nat.lt_or_ge n 10638 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g36 g108 (by decide) p10601 rfl p10529 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g49 (by decide) p10613 rfl p10589 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g32 (by decide) p10631 rfl p10607 rfl
          · rcases Nat.lt_or_ge n 10642 with r6 | l6
            · rcases Nat.lt_or_ge n 10641 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g9 (by decide) p10639 rfl p10631 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g128 g500 (by decide) p10513 rfl p10141 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g243 g675 (by decide) p10399 rfl p9967 rfl
      · rcases Nat.lt_or_ge n 10649 with r4 | l4
        · rcases Nat.lt_or_ge n 10646 with r5 | l5
          · rcases Nat.lt_or_ge n 10645 with r6 | l6
            · rcases Nat.lt_or_ge n 10644 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g16 (by decide) p10639 rfl p10627 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g343 g841 (by decide) p10301 rfl p9803 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g32 g144 (by decide) p10613 rfl p10501 rfl
          · rcases Nat.lt_or_ge n 10648 with r6 | l6
            · rcases Nat.lt_or_ge n 10647 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g49 g169 (by decide) p10597 rfl p10477 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g16 (by decide) p10639 rfl p10631 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g81 (by decide) p10639 rfl p10567 rfl
        · rcases Nat.lt_or_ge n 10652 with r5 | l5
          · rcases Nat.lt_or_ge n 10651 with r6 | l6
            · rcases Nat.lt_or_ge n 10650 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g36 g196 (by decide) p10613 rfl p10453 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g121 (by decide) p10601 rfl p10529 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g392 g500 (by decide) p10259 rfl p10151 rfl
          · rcases Nat.lt_or_ge n 10654 with r6 | l6
            · rcases Nat.lt_or_ge n 10653 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g25 (by decide) p10651 rfl p10627 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g196 (by decide) p10589 rfl p10457 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g27 g125 (by decide) p10627 rfl p10529 rfl
  · rcases Nat.lt_or_ge n 10680 with r2 | l2
    · rcases Nat.lt_or_ge n 10668 with r3 | l3
      · rcases Nat.lt_or_ge n 10662 with r4 | l4
        · rcases Nat.lt_or_ge n 10659 with r5 | l5
          · rcases Nat.lt_or_ge n 10657 with r6 | l6
            · rcases Nat.lt_or_ge n 10656 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g4 g16 (by decide) p10651 rfl p10639 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g49 (by decide) p10631 rfl p10607 rfl
            · rcases Nat.lt_or_ge n 10658 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g128 g144 (by decide) p10529 rfl p10513 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g1 g27 (by decide) p10657 rfl p10631 rfl
          · rcases Nat.lt_or_ge n 10661 with r6 | l6
            · rcases Nat.lt_or_ge n 10660 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g32 (by decide) p10651 rfl p10627 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g729 (by decide) p10651 rfl p9931 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g64 (by decide) p10657 rfl p10597 rfl
        · rcases Nat.lt_or_ge n 10665 with r5 | l5
          · rcases Nat.lt_or_ge n 10664 with r6 | l6
            · rcases Nat.lt_or_ge n 10663 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g49 g361 (by decide) p10613 rfl p10301 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g36 (by decide) p10631 rfl p10627 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g25 (by decide) p10663 rfl p10639 rfl
          · rcases Nat.lt_or_ge n 10667 with r6 | l6
            · rcases Nat.lt_or_ge n 10666 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g64 (by decide) p10657 rfl p10601 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p10657 rfl p10639 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g4 g16 (by decide) p10663 rfl p10651 rfl
      · rcases Nat.lt_or_ge n 10674 with r4 | l4
        · rcases Nat.lt_or_ge n 10671 with r5 | l5
          · rcases Nat.lt_or_ge n 10670 with r6 | l6
            · rcases Nat.lt_or_ge n 10669 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g1 g169 (by decide) p10667 rfl p10499 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g216 (by decide) p10597 rfl p10453 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g81 g169 (by decide) p10589 rfl p10501 rfl
          · rcases Nat.lt_or_ge n 10673 with r6 | l6
            · rcases Nat.lt_or_ge n 10672 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g8 (by decide) p10667 rfl p10663 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g243 (by decide) p10663 rfl p10429 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g16 g72 (by decide) p10657 rfl p10601 rfl
        · rcases Nat.lt_or_ge n 10677 with r5 | l5
          · rcases Nat.lt_or_ge n 10676 with r6 | l6
            · rcases Nat.lt_or_ge n 10675 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g343 g361 (by decide) p10331 rfl p10313 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g36 (by decide) p10667 rfl p10639 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g25 (by decide) p10667 rfl p10651 rfl
          · rcases Nat.lt_or_ge n 10679 with r6 | l6
            · rcases Nat.lt_or_ge n 10678 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g64 g200 (by decide) p10613 rfl p10477 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p10651 rfl p10597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g16 g72 (by decide) p10663 rfl p10607 rfl
    · rcases Nat.lt_or_ge n 10693 with r3 | l3
      · rcases Nat.lt_or_ge n 10687 with r4 | l4
        · rcases Nat.lt_or_ge n 10684 with r5 | l5
          · rcases Nat.lt_or_ge n 10682 with r6 | l6
            · rcases Nat.lt_or_ge n 10681 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g49 g121 (by decide) p10631 rfl p10559 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g324 g392 (by decide) p10357 rfl p10289 rfl
            · rcases Nat.lt_or_ge n 10683 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g25 g81 (by decide) p10657 rfl p10601 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g16 g32 (by decide) p10667 rfl p10651 rfl
          · rcases Nat.lt_or_ge n 10686 with r6 | l6
            · rcases Nat.lt_or_ge n 10685 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g125 (by decide) p10657 rfl p10559 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g256 (by decide) p10613 rfl p10429 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g343 g625 (by decide) p10343 rfl p10061 rfl
        · rcases Nat.lt_or_ge n 10690 with r5 | l5
          · rcases Nat.lt_or_ge n 10689 with r6 | l6
            · rcases Nat.lt_or_ge n 10688 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g36 g128 (by decide) p10651 rfl p10559 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p10687 rfl p10663 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g32 g100 (by decide) p10657 rfl p10589 rfl
          · rcases Nat.lt_or_ge n 10692 with r6 | l6
            · rcases Nat.lt_or_ge n 10691 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g1089 (by decide) p10663 rfl p9601 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g64 (by decide) p10687 rfl p10627 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g1 g25 (by decide) p10691 rfl p10667 rfl
      · rcases Nat.lt_or_ge n 10699 with r4 | l4
        · rcases Nat.lt_or_ge n 10696 with r5 | l5
          · rcases Nat.lt_or_ge n 10695 with r6 | l6
            · rcases Nat.lt_or_ge n 10694 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g36 g216 (by decide) p10657 rfl p10477 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p10667 rfl p10613 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g8 (by decide) p10691 rfl p10687 rfl
          · rcases Nat.lt_or_ge n 10698 with r6 | l6
            · rcases Nat.lt_or_ge n 10697 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g243 (by decide) p10687 rfl p10453 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g100 g108 (by decide) p10597 rfl p10589 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g169 g361 (by decide) p10529 rfl p10337 rfl
        · rcases Nat.lt_or_ge n 10702 with r5 | l5
          · rcases Nat.lt_or_ge n 10701 with r6 | l6
            · rcases Nat.lt_or_ge n 10700 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g32 (by decide) p10691 rfl p10667 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g49 (by decide) p10691 rfl p10651 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g100 g200 (by decide) p10601 rfl p10501 rfl
          · rcases Nat.lt_or_ge n 10704 with r6 | l6
            · rcases Nat.lt_or_ge n 10703 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g225 g243 (by decide) p10477 rfl p10459 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g36 (by decide) p10687 rfl p10667 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g361 g625 (by decide) p10343 rfl p10079 rfl

private lemma c3 (n : ℕ) (hge : 10405 ≤ n) (l0 : 10705 ≤ n) (r0 : n < 10805) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 10755 with r1 | l1
  · rcases Nat.lt_or_ge n 10730 with r2 | l2
    · rcases Nat.lt_or_ge n 10718 with r3 | l3
      · rcases Nat.lt_or_ge n 10712 with r4 | l4
        · rcases Nat.lt_or_ge n 10709 with r5 | l5
          · rcases Nat.lt_or_ge n 10707 with r6 | l6
            · rcases Nat.lt_or_ge n 10706 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g108 g392 (by decide) p10597 rfl p10313 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g243 (by decide) p10657 rfl p10463 rfl
            · rcases Nat.lt_or_ge n 10708 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g16 g100 (by decide) p10691 rfl p10607 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g81 g441 (by decide) p10627 rfl p10267 rfl
          · rcases Nat.lt_or_ge n 10711 with r6 | l6
            · rcases Nat.lt_or_ge n 10710 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g108 g196 (by decide) p10601 rfl p10513 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g121 (by decide) p10709 rfl p10589 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g72 g144 (by decide) p10639 rfl p10567 rfl
        · rcases Nat.lt_or_ge n 10715 with r5 | l5
          · rcases Nat.lt_or_ge n 10714 with r6 | l6
            · rcases Nat.lt_or_ge n 10713 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g25 (by decide) p10711 rfl p10687 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g100 (by decide) p10709 rfl p10613 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g125 (by decide) p10687 rfl p10589 rfl
          · rcases Nat.lt_or_ge n 10717 with r6 | l6
            · rcases Nat.lt_or_ge n 10716 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g64 (by decide) p10711 rfl p10651 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g49 (by decide) p10691 rfl p10667 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g8 g128 (by decide) p10709 rfl p10589 rfl
      · rcases Nat.lt_or_ge n 10724 with r4 | l4
        · rcases Nat.lt_or_ge n 10721 with r5 | l5
          · rcases Nat.lt_or_ge n 10720 with r6 | l6
            · rcases Nat.lt_or_ge n 10719 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g9 g27 (by decide) p10709 rfl p10691 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g32 (by decide) p10711 rfl p10687 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g81 (by decide) p10711 rfl p10639 rfl
          · rcases Nat.lt_or_ge n 10723 with r6 | l6
            · rcases Nat.lt_or_ge n 10722 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g64 g108 (by decide) p10657 rfl p10613 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g125 (by decide) p10601 rfl p10597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g32 g36 (by decide) p10691 rfl p10687 rfl
        · rcases Nat.lt_or_ge n 10727 with r5 | l5
          · rcases Nat.lt_or_ge n 10726 with r6 | l6
            · rcases Nat.lt_or_ge n 10725 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g225 (by decide) p10723 rfl p10499 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g128 (by decide) p10709 rfl p10597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g125 g225 (by decide) p10601 rfl p10501 rfl
          · rcases Nat.lt_or_ge n 10729 with r6 | l6
            · rcases Nat.lt_or_ge n 10728 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g16 (by decide) p10723 rfl p10711 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g169 (by decide) p10607 rfl p10559 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g72 g128 (by decide) p10657 rfl p10601 rfl
    · rcases Nat.lt_or_ge n 10743 with r3 | l3
      · rcases Nat.lt_or_ge n 10737 with r4 | l4
        · rcases Nat.lt_or_ge n 10734 with r5 | l5
          · rcases Nat.lt_or_ge n 10732 with r6 | l6
            · rcases Nat.lt_or_ge n 10731 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g1 g243 (by decide) p10729 rfl p10487 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g64 (by decide) p10723 rfl p10667 rfl
            · rcases Nat.lt_or_ge n 10733 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g9 g81 (by decide) p10723 rfl p10651 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g4 g144 (by decide) p10729 rfl p10589 rfl
          · rcases Nat.lt_or_ge n 10736 with r6 | l6
            · rcases Nat.lt_or_ge n 10735 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g25 (by decide) p10733 rfl p10709 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g108 (by decide) p10663 rfl p10627 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g25 g27 (by decide) p10711 rfl p10709 rfl
        · rcases Nat.lt_or_ge n 10740 with r5 | l5
          · rcases Nat.lt_or_ge n 10739 with r6 | l6
            · rcases Nat.lt_or_ge n 10738 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g4 g8 (by decide) p10733 rfl p10729 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p10729 rfl p10711 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g72 (by decide) p10723 rfl p10667 rfl
          · rcases Nat.lt_or_ge n 10742 with r6 | l6
            · rcases Nat.lt_or_ge n 10741 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g49 (by decide) p10739 rfl p10691 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g32 (by decide) p10733 rfl p10709 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g9 g243 (by decide) p10733 rfl p10499 rfl
      · rcases Nat.lt_or_ge n 10749 with r4 | l4
        · rcases Nat.lt_or_ge n 10746 with r5 | l5
          · rcases Nat.lt_or_ge n 10745 with r6 | l6
            · rcases Nat.lt_or_ge n 10744 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g32 (by decide) p10739 rfl p10711 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g81 g243 (by decide) p10663 rfl p10501 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g36 (by decide) p10729 rfl p10709 rfl
          · rcases Nat.lt_or_ge n 10748 with r6 | l6
            · rcases Nat.lt_or_ge n 10747 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g289 g1225 (by decide) p10457 rfl p9521 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g36 (by decide) p10739 rfl p10711 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g25 (by decide) p10739 rfl p10723 rfl
        · rcases Nat.lt_or_ge n 10752 with r5 | l5
          · rcases Nat.lt_or_ge n 10751 with r6 | l6
            · rcases Nat.lt_or_ge n 10750 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g16 g392 (by decide) p10733 rfl p10357 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g1089 (by decide) p10723 rfl p9661 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g64 g100 (by decide) p10687 rfl p10651 rfl
          · rcases Nat.lt_or_ge n 10754 with r6 | l6
            · rcases Nat.lt_or_ge n 10753 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g121 g125 (by decide) p10631 rfl p10627 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g324 g432 (by decide) p10429 rfl p10321 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g1 g25 (by decide) p10753 rfl p10729 rfl
  · rcases Nat.lt_or_ge n 10780 with r2 | l2
    · rcases Nat.lt_or_ge n 10768 with r3 | l3
      · rcases Nat.lt_or_ge n 10762 with r4 | l4
        · rcases Nat.lt_or_ge n 10759 with r5 | l5
          · rcases Nat.lt_or_ge n 10757 with r6 | l6
            · rcases Nat.lt_or_ge n 10756 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g16 g32 (by decide) p10739 rfl p10723 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g125 (by decide) p10729 rfl p10631 rfl
            · rcases Nat.lt_or_ge n 10758 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g4 g100 (by decide) p10753 rfl p10657 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g25 g49 (by decide) p10733 rfl p10709 rfl
          · rcases Nat.lt_or_ge n 10761 with r6 | l6
            · rcases Nat.lt_or_ge n 10760 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g36 g72 (by decide) p10723 rfl p10687 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g49 (by decide) p10733 rfl p10711 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g8 g32 (by decide) p10753 rfl p10729 rfl
        · rcases Nat.lt_or_ge n 10765 with r5 | l5
          · rcases Nat.lt_or_ge n 10764 with r6 | l6
            · rcases Nat.lt_or_ge n 10763 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g9 g441 (by decide) p10753 rfl p10321 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g100 (by decide) p10691 rfl p10663 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g125 (by decide) p10739 rfl p10639 rfl
          · rcases Nat.lt_or_ge n 10767 with r6 | l6
            · rcases Nat.lt_or_ge n 10766 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g36 (by decide) p10733 rfl p10729 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g169 (by decide) p10739 rfl p10597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g100 g128 (by decide) p10667 rfl p10639 rfl
      · rcases Nat.lt_or_ge n 10774 with r4 | l4
        · rcases Nat.lt_or_ge n 10771 with r5 | l5
          · rcases Nat.lt_or_ge n 10770 with r6 | l6
            · rcases Nat.lt_or_ge n 10769 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g81 g675 (by decide) p10687 rfl p10093 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g36 (by decide) p10753 rfl p10733 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g169 g343 (by decide) p10601 rfl p10427 rfl
          · rcases Nat.lt_or_ge n 10773 with r6 | l6
            · rcases Nat.lt_or_ge n 10772 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g108 (by decide) p10739 rfl p10663 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g49 (by decide) p10771 rfl p10723 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g64 g484 (by decide) p10709 rfl p10289 rfl
        · rcases Nat.lt_or_ge n 10777 with r5 | l5
          · rcases Nat.lt_or_ge n 10776 with r6 | l6
            · rcases Nat.lt_or_ge n 10775 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g243 g441 (by decide) p10531 rfl p10333 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g36 (by decide) p10771 rfl p10739 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g125 g169 (by decide) p10651 rfl p10607 rfl
          · rcases Nat.lt_or_ge n 10779 with r6 | l6
            · rcases Nat.lt_or_ge n 10778 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g324 g1568 (by decide) p10453 rfl p9209 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g49 (by decide) p10753 rfl p10729 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g8 g128 (by decide) p10771 rfl p10651 rfl
    · rcases Nat.lt_or_ge n 10793 with r3 | l3
      · rcases Nat.lt_or_ge n 10787 with r4 | l4
        · rcases Nat.lt_or_ge n 10784 with r5 | l5
          · rcases Nat.lt_or_ge n 10782 with r6 | l6
            · rcases Nat.lt_or_ge n 10781 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g9 g27 (by decide) p10771 rfl p10753 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g324 (by decide) p10709 rfl p10457 rfl
            · rcases Nat.lt_or_ge n 10783 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g1 g49 (by decide) p10781 rfl p10733 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g72 g144 (by decide) p10711 rfl p10639 rfl
          · rcases Nat.lt_or_ge n 10786 with r6 | l6
            · rcases Nat.lt_or_ge n 10785 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g121 g225 (by decide) p10663 rfl p10559 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g32 (by decide) p10781 rfl p10753 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g675 g1089 (by decide) p10111 rfl p9697 rfl
        · rcases Nat.lt_or_ge n 10790 with r5 | l5
          · rcases Nat.lt_or_ge n 10789 with r6 | l6
            · rcases Nat.lt_or_ge n 10788 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g16 g64 (by decide) p10771 rfl p10723 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g121 (by decide) p10739 rfl p10667 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g36 (by decide) p10781 rfl p10753 rfl
          · rcases Nat.lt_or_ge n 10792 with r6 | l6
            · rcases Nat.lt_or_ge n 10791 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g9 (by decide) p10789 rfl p10781 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g100 g128 (by decide) p10691 rfl p10663 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g81 g125 (by decide) p10711 rfl p10667 rfl
      · rcases Nat.lt_or_ge n 10799 with r4 | l4
        · rcases Nat.lt_or_ge n 10796 with r5 | l5
          · rcases Nat.lt_or_ge n 10795 with r6 | l6
            · rcases Nat.lt_or_ge n 10794 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g64 (by decide) p10789 rfl p10729 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g361 g625 (by decide) p10433 rfl p10169 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g72 g108 (by decide) p10723 rfl p10687 rfl
          · rcases Nat.lt_or_ge n 10798 with r6 | l6
            · rcases Nat.lt_or_ge n 10797 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g169 (by decide) p10771 rfl p10627 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g16 (by decide) p10789 rfl p10781 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g27 (by decide) p10789 rfl p10771 rfl
        · rcases Nat.lt_or_ge n 10802 with r5 | l5
          · rcases Nat.lt_or_ge n 10801 with r6 | l6
            · rcases Nat.lt_or_ge n 10800 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g108 g400 (by decide) p10691 rfl p10399 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g169 (by decide) p10799 rfl p10631 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g72 g144 (by decide) p10729 rfl p10657 rfl
          · rcases Nat.lt_or_ge n 10804 with r6 | l6
            · rcases Nat.lt_or_ge n 10803 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g49 g243 (by decide) p10753 rfl p10559 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g32 (by decide) p10799 rfl p10771 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g81 g1125 (by decide) p10723 rfl p9679 rfl

private lemma c4 (n : ℕ) (hge : 10405 ≤ n) (l0 : 10805 ≤ n) (r0 : n < 10905) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 10855 with r1 | l1
  · rcases Nat.lt_or_ge n 10830 with r2 | l2
    · rcases Nat.lt_or_ge n 10818 with r3 | l3
      · rcases Nat.lt_or_ge n 10812 with r4 | l4
        · rcases Nat.lt_or_ge n 10809 with r5 | l5
          · rcases Nat.lt_or_ge n 10807 with r6 | l6
            · rcases Nat.lt_or_ge n 10806 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g16 g72 (by decide) p10789 rfl p10733 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g343 (by decide) p10781 rfl p10463 rfl
            · rcases Nat.lt_or_ge n 10808 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g8 g36 (by decide) p10799 rfl p10771 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g9 g27 (by decide) p10799 rfl p10781 rfl
          · rcases Nat.lt_or_ge n 10811 with r6 | l6
            · rcases Nat.lt_or_ge n 10810 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g100 g196 (by decide) p10709 rfl p10613 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g81 g243 (by decide) p10729 rfl p10567 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g72 g100 (by decide) p10739 rfl p10711 rfl
        · rcases Nat.lt_or_ge n 10815 with r5 | l5
          · rcases Nat.lt_or_ge n 10814 with r6 | l6
            · rcases Nat.lt_or_ge n 10813 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g121 g125 (by decide) p10691 rfl p10687 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g200 (by decide) p10781 rfl p10613 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g81 (by decide) p10789 rfl p10733 rfl
          · rcases Nat.lt_or_ge n 10817 with r6 | l6
            · rcases Nat.lt_or_ge n 10816 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g128 (by decide) p10799 rfl p10687 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g125 (by decide) p10789 rfl p10691 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g36 g64 (by decide) p10781 rfl p10753 rfl
      · rcases Nat.lt_or_ge n 10824 with r4 | l4
        · rcases Nat.lt_or_ge n 10821 with r5 | l5
          · rcases Nat.lt_or_ge n 10820 with r6 | l6
            · rcases Nat.lt_or_ge n 10819 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g289 g361 (by decide) p10529 rfl p10457 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g108 g128 (by decide) p10711 rfl p10691 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g49 g81 (by decide) p10771 rfl p10739 rfl
          · rcases Nat.lt_or_ge n 10823 with r6 | l6
            · rcases Nat.lt_or_ge n 10822 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g392 (by decide) p10789 rfl p10429 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g225 g729 (by decide) p10597 rfl p10093 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g100 g196 (by decide) p10723 rfl p10627 rfl
        · rcases Nat.lt_or_ge n 10827 with r5 | l5
          · rcases Nat.lt_or_ge n 10826 with r6 | l6
            · rcases Nat.lt_or_ge n 10825 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g361 (by decide) p10799 rfl p10463 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g72 (by decide) p10789 rfl p10753 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g169 (by decide) p10799 rfl p10657 rfl
          · rcases Nat.lt_or_ge n 10829 with r6 | l6
            · rcases Nat.lt_or_ge n 10828 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g196 g200 (by decide) p10631 rfl p10627 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g729 g1089 (by decide) p10099 rfl p9739 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g100 g216 (by decide) p10729 rfl p10613 rfl
    · rcases Nat.lt_or_ge n 10843 with r3 | l3
      · rcases Nat.lt_or_ge n 10837 with r4 | l4
        · rcases Nat.lt_or_ge n 10834 with r5 | l5
          · rcases Nat.lt_or_ge n 10832 with r6 | l6
            · rcases Nat.lt_or_ge n 10831 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g49 g121 (by decide) p10781 rfl p10709 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g108 (by decide) p10799 rfl p10723 rfl
            · rcases Nat.lt_or_ge n 10833 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g1 g121 (by decide) p10831 rfl p10711 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g100 g400 (by decide) p10733 rfl p10433 rfl
          · rcases Nat.lt_or_ge n 10836 with r6 | l6
            · rcases Nat.lt_or_ge n 10835 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g125 (by decide) p10753 rfl p10709 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g36 (by decide) p10831 rfl p10799 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g125 g169 (by decide) p10711 rfl p10667 rfl
        · rcases Nat.lt_or_ge n 10840 with r5 | l5
          · rcases Nat.lt_or_ge n 10839 with r6 | l6
            · rcases Nat.lt_or_ge n 10838 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g108 g128 (by decide) p10729 rfl p10709 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g49 (by decide) p10837 rfl p10789 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g100 (by decide) p10831 rfl p10739 rfl
          · rcases Nat.lt_or_ge n 10842 with r6 | l6
            · rcases Nat.lt_or_ge n 10841 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g243 (by decide) p10831 rfl p10597 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g108 (by decide) p10837 rfl p10733 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g343 g529 (by decide) p10499 rfl p10313 rfl
      · rcases Nat.lt_or_ge n 10849 with r4 | l4
        · rcases Nat.lt_or_ge n 10846 with r5 | l5
          · rcases Nat.lt_or_ge n 10845 with r6 | l6
            · rcases Nat.lt_or_ge n 10844 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g72 g216 (by decide) p10771 rfl p10627 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g243 (by decide) p10723 rfl p10601 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g64 (by decide) p10837 rfl p10781 rfl
          · rcases Nat.lt_or_ge n 10848 with r6 | l6
            · rcases Nat.lt_or_ge n 10847 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g1125 (by decide) p10837 rfl p9721 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g108 (by decide) p10831 rfl p10739 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g49 (by decide) p10847 rfl p10799 rfl
        · rcases Nat.lt_or_ge n 10852 with r5 | l5
          · rcases Nat.lt_or_ge n 10851 with r6 | l6
            · rcases Nat.lt_or_ge n 10850 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g392 g512 (by decide) p10457 rfl p10337 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g243 (by decide) p10729 rfl p10607 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g128 (by decide) p10847 rfl p10723 rfl
          · rcases Nat.lt_or_ge n 10854 with r6 | l6
            · rcases Nat.lt_or_ge n 10853 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g225 (by decide) p10771 rfl p10627 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g64 (by decide) p10837 rfl p10789 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g1 g121 (by decide) p10853 rfl p10733 rfl
  · rcases Nat.lt_or_ge n 10880 with r2 | l2
    · rcases Nat.lt_or_ge n 10868 with r3 | l3
      · rcases Nat.lt_or_ge n 10862 with r4 | l4
        · rcases Nat.lt_or_ge n 10859 with r5 | l5
          · rcases Nat.lt_or_ge n 10857 with r6 | l6
            · rcases Nat.lt_or_ge n 10856 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g8 g144 (by decide) p10847 rfl p10711 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g25 (by decide) p10847 rfl p10831 rfl
            · rcases Nat.lt_or_ge n 10858 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g4 g128 (by decide) p10853 rfl p10729 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g27 g125 (by decide) p10831 rfl p10733 rfl
          · rcases Nat.lt_or_ge n 10861 with r6 | l6
            · rcases Nat.lt_or_ge n 10860 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g196 g400 (by decide) p10663 rfl p10459 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g121 (by decide) p10859 rfl p10739 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g8 g72 (by decide) p10853 rfl p10789 rfl
        · rcases Nat.lt_or_ge n 10865 with r5 | l5
          · rcases Nat.lt_or_ge n 10864 with r6 | l6
            · rcases Nat.lt_or_ge n 10863 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g9 (by decide) p10861 rfl p10853 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p10859 rfl p10847 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g125 (by decide) p10837 rfl p10739 rfl
          · rcases Nat.lt_or_ge n 10867 with r6 | l6
            · rcases Nat.lt_or_ge n 10866 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g432 (by decide) p10861 rfl p10433 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g529 g1369 (by decide) p10337 rfl p9497 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g8 g36 (by decide) p10859 rfl p10831 rfl
      · rcases Nat.lt_or_ge n 10874 with r4 | l4
        · rcases Nat.lt_or_ge n 10871 with r5 | l5
          · rcases Nat.lt_or_ge n 10870 with r6 | l6
            · rcases Nat.lt_or_ge n 10869 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g1 g9 (by decide) p10867 rfl p10859 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g16 (by decide) p10861 rfl p10853 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g81 (by decide) p10861 rfl p10789 rfl
          · rcases Nat.lt_or_ge n 10873 with r6 | l6
            · rcases Nat.lt_or_ge n 10872 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g72 (by decide) p10867 rfl p10799 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g343 (by decide) p10847 rfl p10529 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g36 g144 (by decide) p10837 rfl p10729 rfl
        · rcases Nat.lt_or_ge n 10877 with r5 | l5
          · rcases Nat.lt_or_ge n 10876 with r6 | l6
            · rcases Nat.lt_or_ge n 10875 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g27 g121 (by decide) p10847 rfl p10753 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g16 (by decide) p10867 rfl p10859 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g225 (by decide) p10867 rfl p10651 rfl
          · rcases Nat.lt_or_ge n 10879 with r6 | l6
            · rcases Nat.lt_or_ge n 10878 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g144 (by decide) p10861 rfl p10733 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g125 (by decide) p10853 rfl p10753 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g32 g108 (by decide) p10847 rfl p10771 rfl
    · rcases Nat.lt_or_ge n 10893 with r3 | l3
      · rcases Nat.lt_or_ge n 10887 with r4 | l4
        · rcases Nat.lt_or_ge n 10884 with r5 | l5
          · rcases Nat.lt_or_ge n 10882 with r6 | l6
            · rcases Nat.lt_or_ge n 10881 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g27 g49 (by decide) p10853 rfl p10831 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g100 g128 (by decide) p10781 rfl p10753 rfl
            · rcases Nat.lt_or_ge n 10883 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g225 g243 (by decide) p10657 rfl p10639 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g16 g36 (by decide) p10867 rfl p10847 rfl
          · rcases Nat.lt_or_ge n 10886 with r6 | l6
            · rcases Nat.lt_or_ge n 10885 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g25 (by decide) p10883 rfl p10859 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g288 (by decide) p10853 rfl p10597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g25 g27 (by decide) p10861 rfl p10859 rfl
        · rcases Nat.lt_or_ge n 10890 with r5 | l5
          · rcases Nat.lt_or_ge n 10889 with r6 | l6
            · rcases Nat.lt_or_ge n 10888 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g4 g196 (by decide) p10883 rfl p10691 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g225 (by decide) p10861 rfl p10663 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g36 g100 (by decide) p10853 rfl p10789 rfl
          · rcases Nat.lt_or_ge n 10892 with r6 | l6
            · rcases Nat.lt_or_ge n 10891 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g289 (by decide) p10889 rfl p10601 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g32 (by decide) p10883 rfl p10859 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g1 g9 (by decide) p10891 rfl p10883 rfl
      · rcases Nat.lt_or_ge n 10899 with r4 | l4
        · rcases Nat.lt_or_ge n 10896 with r5 | l5
          · rcases Nat.lt_or_ge n 10895 with r6 | l6
            · rcases Nat.lt_or_ge n 10894 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g32 (by decide) p10889 rfl p10861 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g243 (by decide) p10867 rfl p10651 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g36 (by decide) p10891 rfl p10859 rfl
          · rcases Nat.lt_or_ge n 10898 with r6 | l6
            · rcases Nat.lt_or_ge n 10897 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g49 g125 (by decide) p10847 rfl p10771 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g36 (by decide) p10889 rfl p10861 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g169 (by decide) p10889 rfl p10729 rfl
        · rcases Nat.lt_or_ge n 10902 with r5 | l5
          · rcases Nat.lt_or_ge n 10901 with r6 | l6
            · rcases Nat.lt_or_ge n 10900 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g16 (by decide) p10891 rfl p10883 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g243 (by decide) p10891 rfl p10657 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g64 g288 (by decide) p10837 rfl p10613 rfl
          · rcases Nat.lt_or_ge n 10904 with r6 | l6
            · rcases Nat.lt_or_ge n 10903 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g49 g121 (by decide) p10853 rfl p10781 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g72 (by decide) p10867 rfl p10831 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g1 g441 (by decide) p10903 rfl p10463 rfl

private lemma c5 (n : ℕ) (hge : 10405 ≤ n) (l0 : 10905 ≤ n) (r0 : n < 11005) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 10955 with r1 | l1
  · rcases Nat.lt_or_ge n 10930 with r2 | l2
    · rcases Nat.lt_or_ge n 10918 with r3 | l3
      · rcases Nat.lt_or_ge n 10912 with r4 | l4
        · rcases Nat.lt_or_ge n 10909 with r5 | l5
          · rcases Nat.lt_or_ge n 10907 with r6 | l6
            · rcases Nat.lt_or_ge n 10906 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g16 g196 (by decide) p10889 rfl p10709 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g243 (by decide) p10781 rfl p10663 rfl
            · rcases Nat.lt_or_ge n 10908 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g4 g16 (by decide) p10903 rfl p10891 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g25 g49 (by decide) p10883 rfl p10859 rfl
          · rcases Nat.lt_or_ge n 10911 with r6 | l6
            · rcases Nat.lt_or_ge n 10910 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g72 g128 (by decide) p10837 rfl p10781 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g27 (by decide) p10909 rfl p10883 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g8 g64 (by decide) p10903 rfl p10847 rfl
        · rcases Nat.lt_or_ge n 10915 with r5 | l5
          · rcases Nat.lt_or_ge n 10914 with r6 | l6
            · rcases Nat.lt_or_ge n 10913 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g9 g81 (by decide) p10903 rfl p10831 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g256 (by decide) p10909 rfl p10657 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g125 (by decide) p10889 rfl p10789 rfl
          · rcases Nat.lt_or_ge n 10917 with r6 | l6
            · rcases Nat.lt_or_ge n 10916 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g144 (by decide) p10883 rfl p10771 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g27 (by decide) p10891 rfl p10889 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g8 g64 (by decide) p10909 rfl p10853 rfl
      · rcases Nat.lt_or_ge n 10924 with r4 | l4
        · rcases Nat.lt_or_ge n 10921 with r5 | l5
          · rcases Nat.lt_or_ge n 10920 with r6 | l6
            · rcases Nat.lt_or_ge n 10919 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g9 g27 (by decide) p10909 rfl p10891 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g36 (by decide) p10903 rfl p10883 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g121 g289 (by decide) p10799 rfl p10631 rfl
          · rcases Nat.lt_or_ge n 10923 with r6 | l6
            · rcases Nat.lt_or_ge n 10922 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g324 (by decide) p10889 rfl p10597 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g169 g675 (by decide) p10753 rfl p10247 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g32 g64 (by decide) p10891 rfl p10859 rfl
        · rcases Nat.lt_or_ge n 10927 with r5 | l5
          · rcases Nat.lt_or_ge n 10926 with r6 | l6
            · rcases Nat.lt_or_ge n 10925 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g125 g1323 (by decide) p10799 rfl p9601 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g36 (by decide) p10909 rfl p10889 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g625 g2809 (by decide) p10301 rfl p8117 rfl
          · rcases Nat.lt_or_ge n 10929 with r6 | l6
            · rcases Nat.lt_or_ge n 10928 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g36 g128 (by decide) p10891 rfl p10799 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g81 (by decide) p10903 rfl p10847 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g196 g200 (by decide) p10733 rfl p10729 rfl
    · rcases Nat.lt_or_ge n 10943 with r3 | l3
      · rcases Nat.lt_or_ge n 10937 with r4 | l4
        · rcases Nat.lt_or_ge n 10934 with r5 | l5
          · rcases Nat.lt_or_ge n 10932 with r6 | l6
            · rcases Nat.lt_or_ge n 10931 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g27 g243 (by decide) p10903 rfl p10687 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g72 (by decide) p10867 rfl p10859 rfl
            · rcases Nat.lt_or_ge n 10933 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g49 g343 (by decide) p10883 rfl p10589 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g72 g144 (by decide) p10861 rfl p10789 rfl
          · rcases Nat.lt_or_ge n 10936 with r6 | l6
            · rcases Nat.lt_or_ge n 10935 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g81 (by decide) p10909 rfl p10853 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g196 (by decide) p10903 rfl p10739 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g27 g225 (by decide) p10909 rfl p10711 rfl
        · rcases Nat.lt_or_ge n 10940 with r5 | l5
          · rcases Nat.lt_or_ge n 10939 with r6 | l6
            · rcases Nat.lt_or_ge n 10938 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g100 g324 (by decide) p10837 rfl p10613 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g49 (by decide) p10937 rfl p10889 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g36 g72 (by decide) p10903 rfl p10867 rfl
          · rcases Nat.lt_or_ge n 10942 with r6 | l6
            · rcases Nat.lt_or_ge n 10941 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g49 (by decide) p10939 rfl p10891 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g32 (by decide) p10937 rfl p10909 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g81 g441 (by decide) p10861 rfl p10501 rfl
      · rcases Nat.lt_or_ge n 10949 with r4 | l4
        · rcases Nat.lt_or_ge n 10946 with r5 | l5
          · rcases Nat.lt_or_ge n 10945 with r6 | l6
            · rcases Nat.lt_or_ge n 10944 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g144 (by decide) p10939 rfl p10799 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g343 g841 (by decide) p10601 rfl p10103 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g36 (by decide) p10937 rfl p10909 rfl
          · rcases Nat.lt_or_ge n 10948 with r6 | l6
            · rcases Nat.lt_or_ge n 10947 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g289 (by decide) p10937 rfl p10657 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g64 (by decide) p10939 rfl p10883 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g81 (by decide) p10939 rfl p10867 rfl
        · rcases Nat.lt_or_ge n 10952 with r5 | l5
          · rcases Nat.lt_or_ge n 10951 with r6 | l6
            · rcases Nat.lt_or_ge n 10950 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g196 g216 (by decide) p10753 rfl p10733 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g169 (by decide) p10949 rfl p10781 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g288 g324 (by decide) p10663 rfl p10627 rfl
          · rcases Nat.lt_or_ge n 10954 with r6 | l6
            · rcases Nat.lt_or_ge n 10953 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g49 g121 (by decide) p10903 rfl p10831 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p10949 rfl p10937 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g225 g243 (by decide) p10729 rfl p10711 rfl
  · rcases Nat.lt_or_ge n 10980 with r2 | l2
    · rcases Nat.lt_or_ge n 10968 with r3 | l3
      · rcases Nat.lt_or_ge n 10962 with r4 | l4
        · rcases Nat.lt_or_ge n 10959 with r5 | l5
          · rcases Nat.lt_or_ge n 10957 with r6 | l6
            · rcases Nat.lt_or_ge n 10956 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g16 g64 (by decide) p10939 rfl p10891 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g289 (by decide) p10831 rfl p10667 rfl
            · rcases Nat.lt_or_ge n 10958 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g8 g500 (by decide) p10949 rfl p10457 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g1 g9 (by decide) p10957 rfl p10949 rfl
          · rcases Nat.lt_or_ge n 10961 with r6 | l6
            · rcases Nat.lt_or_ge n 10960 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g100 g128 (by decide) p10859 rfl p10831 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1089 g1331 (by decide) p9871 rfl p9629 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g72 (by decide) p10957 rfl p10889 rfl
        · rcases Nat.lt_or_ge n 10965 with r5 | l5
          · rcases Nat.lt_or_ge n 10964 with r6 | l6
            · rcases Nat.lt_or_ge n 10963 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g125 (by decide) p10937 rfl p10837 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g324 (by decide) p10891 rfl p10639 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g27 (by decide) p10939 rfl p10937 rfl
          · rcases Nat.lt_or_ge n 10967 with r6 | l6
            · rcases Nat.lt_or_ge n 10966 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g16 (by decide) p10957 rfl p10949 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p10957 rfl p10939 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g64 g100 (by decide) p10903 rfl p10867 rfl
      · rcases Nat.lt_or_ge n 10974 with r4 | l4
        · rcases Nat.lt_or_ge n 10971 with r5 | l5
          · rcases Nat.lt_or_ge n 10970 with r6 | l6
            · rcases Nat.lt_or_ge n 10969 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g121 g169 (by decide) p10847 rfl p10799 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g108 (by decide) p10937 rfl p10861 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g81 g343 (by decide) p10889 rfl p10627 rfl
          · rcases Nat.lt_or_ge n 10973 with r6 | l6
            · rcases Nat.lt_or_ge n 10972 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g200 (by decide) p10939 rfl p10771 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g81 g125 (by decide) p10891 rfl p10847 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g16 g36 (by decide) p10957 rfl p10937 rfl
        · rcases Nat.lt_or_ge n 10977 with r5 | l5
          · rcases Nat.lt_or_ge n 10976 with r6 | l6
            · rcases Nat.lt_or_ge n 10975 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g25 (by decide) p10973 rfl p10949 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g72 (by decide) p10939 rfl p10903 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g243 (by decide) p10949 rfl p10733 rfl
          · rcases Nat.lt_or_ge n 10979 with r6 | l6
            · rcases Nat.lt_or_ge n 10978 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g196 (by decide) p10973 rfl p10781 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g225 (by decide) p10853 rfl p10753 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g256 g288 (by decide) p10723 rfl p10691 rfl
    · rcases Nat.lt_or_ge n 10993 with r3 | l3
      · rcases Nat.lt_or_ge n 10987 with r4 | l4
        · rcases Nat.lt_or_ge n 10984 with r5 | l5
          · rcases Nat.lt_or_ge n 10982 with r6 | l6
            · rcases Nat.lt_or_ge n 10981 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g1 g121 (by decide) p10979 rfl p10859 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g32 (by decide) p10973 rfl p10949 rfl
            · rcases Nat.lt_or_ge n 10983 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g9 g25 (by decide) p10973 rfl p10957 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g4 g100 (by decide) p10979 rfl p10883 rfl
          · rcases Nat.lt_or_ge n 10986 with r6 | l6
            · rcases Nat.lt_or_ge n 10985 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g81 (by decide) p10957 rfl p10903 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g196 (by decide) p10949 rfl p10789 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g49 g125 (by decide) p10937 rfl p10861 rfl
        · rcases Nat.lt_or_ge n 10990 with r5 | l5
          · rcases Nat.lt_or_ge n 10989 with r6 | l6
            · rcases Nat.lt_or_ge n 10988 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g128 (by decide) p10979 rfl p10859 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g9 (by decide) p10987 rfl p10979 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g32 (by decide) p10973 rfl p10957 rfl
          · rcases Nat.lt_or_ge n 10992 with r6 | l6
            · rcases Nat.lt_or_ge n 10991 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g1089 (by decide) p10909 rfl p9901 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g100 (by decide) p10987 rfl p10891 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g125 g361 (by decide) p10867 rfl p10631 rfl
      · rcases Nat.lt_or_ge n 10999 with r4 | l4
        · rcases Nat.lt_or_ge n 10996 with r5 | l5
          · rcases Nat.lt_or_ge n 10995 with r6 | l6
            · rcases Nat.lt_or_ge n 10994 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g36 g392 (by decide) p10957 rfl p10601 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g343 (by decide) p10993 rfl p10651 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g16 (by decide) p10987 rfl p10979 rfl
          · rcases Nat.lt_or_ge n 10998 with r6 | l6
            · rcases Nat.lt_or_ge n 10997 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g225 (by decide) p10987 rfl p10771 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g108 (by decide) p10993 rfl p10889 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g25 g49 (by decide) p10973 rfl p10949 rfl
        · rcases Nat.lt_or_ge n 11002 with r5 | l5
          · rcases Nat.lt_or_ge n 11001 with r6 | l6
            · rcases Nat.lt_or_ge n 11000 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g108 g200 (by decide) p10891 rfl p10799 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g169 (by decide) p10973 rfl p10831 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g64 (by decide) p10993 rfl p10937 rfl
          · rcases Nat.lt_or_ge n 11004 with r6 | l6
            · rcases Nat.lt_or_ge n 11003 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g729 (by decide) p10993 rfl p10273 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g64 (by decide) p10987 rfl p10939 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g1 g25 (by decide) p11003 rfl p10979 rfl

private lemma c6 (n : ℕ) (hge : 10405 ≤ n) (l0 : 11005 ≤ n) (r0 : n < 11105) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 11055 with r1 | l1
  · rcases Nat.lt_or_ge n 11030 with r2 | l2
    · rcases Nat.lt_or_ge n 11018 with r3 | l3
      · rcases Nat.lt_or_ge n 11012 with r4 | l4
        · rcases Nat.lt_or_ge n 11009 with r5 | l5
          · rcases Nat.lt_or_ge n 11007 with r6 | l6
            · rcases Nat.lt_or_ge n 11006 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g32 g144 (by decide) p10973 rfl p10861 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g49 (by decide) p10979 rfl p10957 rfl
            · rcases Nat.lt_or_ge n 11008 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g4 g400 (by decide) p11003 rfl p10607 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g125 g441 (by decide) p10883 rfl p10567 rfl
          · rcases Nat.lt_or_ge n 11011 with r6 | l6
            · rcases Nat.lt_or_ge n 11010 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g36 (by decide) p10993 rfl p10973 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g343 (by decide) p10889 rfl p10667 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g8 g32 (by decide) p11003 rfl p10979 rfl
        · rcases Nat.lt_or_ge n 11015 with r5 | l5
          · rcases Nat.lt_or_ge n 11014 with r6 | l6
            · rcases Nat.lt_or_ge n 11013 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g9 g25 (by decide) p11003 rfl p10987 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g400 (by decide) p10949 rfl p10613 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g125 (by decide) p10987 rfl p10889 rfl
          · rcases Nat.lt_or_ge n 11017 with r6 | l6
            · rcases Nat.lt_or_ge n 11016 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g36 g216 (by decide) p10979 rfl p10799 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g169 (by decide) p10891 rfl p10847 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g108 g128 (by decide) p10909 rfl p10889 rfl
      · rcases Nat.lt_or_ge n 11024 with r4 | l4
        · rcases Nat.lt_or_ge n 11021 with r5 | l5
          · rcases Nat.lt_or_ge n 11020 with r6 | l6
            · rcases Nat.lt_or_ge n 11019 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g25 g81 (by decide) p10993 rfl p10937 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g32 (by decide) p11003 rfl p10987 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g81 (by decide) p10993 rfl p10939 rfl
          · rcases Nat.lt_or_ge n 11023 with r6 | l6
            · rcases Nat.lt_or_ge n 11022 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g64 g72 (by decide) p10957 rfl p10949 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g169 (by decide) p10973 rfl p10853 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g36 g392 (by decide) p10987 rfl p10631 rfl
        · rcases Nat.lt_or_ge n 11027 with r5 | l5
          · rcases Nat.lt_or_ge n 11026 with r6 | l6
            · rcases Nat.lt_or_ge n 11025 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g121 g225 (by decide) p10903 rfl p10799 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g512 (by decide) p10993 rfl p10513 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1125 g2025 (by decide) p9901 rfl p9001 rfl
          · rcases Nat.lt_or_ge n 11029 with r6 | l6
            · rcases Nat.lt_or_ge n 11028 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g144 g196 (by decide) p10883 rfl p10831 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p11027 rfl p11003 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g36 g72 (by decide) p10993 rfl p10957 rfl
    · rcases Nat.lt_or_ge n 11043 with r3 | l3
      · rcases Nat.lt_or_ge n 11037 with r4 | l4
        · rcases Nat.lt_or_ge n 11034 with r5 | l5
          · rcases Nat.lt_or_ge n 11032 with r6 | l6
            · rcases Nat.lt_or_ge n 11031 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g27 g81 (by decide) p11003 rfl p10949 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g128 (by decide) p11027 rfl p10903 rfl
            · rcases Nat.lt_or_ge n 11033 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g243 g675 (by decide) p10789 rfl p10357 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g144 g196 (by decide) p10889 rfl p10837 rfl
          · rcases Nat.lt_or_ge n 11036 with r6 | l6
            · rcases Nat.lt_or_ge n 11035 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g125 g343 (by decide) p10909 rfl p10691 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g32 (by decide) p11027 rfl p11003 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g49 (by decide) p11027 rfl p10987 rfl
        · rcases Nat.lt_or_ge n 11040 with r5 | l5
          · rcases Nat.lt_or_ge n 11039 with r6 | l6
            · rcases Nat.lt_or_ge n 11038 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g64 g100 (by decide) p10973 rfl p10937 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g81 g441 (by decide) p10957 rfl p10597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g36 g100 (by decide) p11003 rfl p10939 rfl
          · rcases Nat.lt_or_ge n 11042 with r6 | l6
            · rcases Nat.lt_or_ge n 11041 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g961 g2209 (by decide) p10079 rfl p8831 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g288 g512 (by decide) p10753 rfl p10529 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g49 g243 (by decide) p10993 rfl p10799 rfl
      · rcases Nat.lt_or_ge n 11049 with r4 | l4
        · rcases Nat.lt_or_ge n 11046 with r5 | l5
          · rcases Nat.lt_or_ge n 11045 with r6 | l6
            · rcases Nat.lt_or_ge n 11044 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g16 g64 (by decide) p11027 rfl p10979 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g675 g1323 (by decide) p10369 rfl p9721 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g72 g108 (by decide) p10973 rfl p10937 rfl
          · rcases Nat.lt_or_ge n 11048 with r6 | l6
            · rcases Nat.lt_or_ge n 11047 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1369 g2197 (by decide) p9677 rfl p8849 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g108 g144 (by decide) p10939 rfl p10903 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g361 (by decide) p11047 rfl p10687 rfl
        · rcases Nat.lt_or_ge n 11052 with r5 | l5
          · rcases Nat.lt_or_ge n 11051 with r6 | l6
            · rcases Nat.lt_or_ge n 11050 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g100 g196 (by decide) p10949 rfl p10853 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g729 g1331 (by decide) p10321 rfl p9719 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g64 (by decide) p11047 rfl p10987 rfl
          · rcases Nat.lt_or_ge n 11054 with r6 | l6
            · rcases Nat.lt_or_ge n 11053 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g49 (by decide) p11027 rfl p11003 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g144 g200 (by decide) p10909 rfl p10853 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g27 g81 (by decide) p11027 rfl p10973 rfl
  · rcases Nat.lt_or_ge n 11080 with r2 | l2
    · rcases Nat.lt_or_ge n 11068 with r3 | l3
      · rcases Nat.lt_or_ge n 11062 with r4 | l4
        · rcases Nat.lt_or_ge n 11059 with r5 | l5
          · rcases Nat.lt_or_ge n 11057 with r6 | l6
            · rcases Nat.lt_or_ge n 11056 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g8 g196 (by decide) p11047 rfl p10859 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g225 (by decide) p11047 rfl p10831 rfl
            · rcases Nat.lt_or_ge n 11058 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g64 g100 (by decide) p10993 rfl p10957 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g1 g121 (by decide) p11057 rfl p10937 rfl
          · rcases Nat.lt_or_ge n 11061 with r6 | l6
            · rcases Nat.lt_or_ge n 11060 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g72 (by decide) p11027 rfl p10987 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g81 (by decide) p11059 rfl p10979 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g200 (by decide) p11057 rfl p10861 rfl
        · rcases Nat.lt_or_ge n 11065 with r5 | l5
          · rcases Nat.lt_or_ge n 11064 with r6 | l6
            · rcases Nat.lt_or_ge n 11063 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g125 g225 (by decide) p10937 rfl p10837 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p11059 rfl p11047 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g125 g841 (by decide) p10939 rfl p10223 rfl
          · rcases Nat.lt_or_ge n 11067 with r6 | l6
            · rcases Nat.lt_or_ge n 11066 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g72 (by decide) p11057 rfl p10993 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g343 (by decide) p11057 rfl p10723 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g8 g64 (by decide) p11059 rfl p11003 rfl
      · rcases Nat.lt_or_ge n 11074 with r4 | l4
        · rcases Nat.lt_or_ge n 11071 with r5 | l5
          · rcases Nat.lt_or_ge n 11070 with r6 | l6
            · rcases Nat.lt_or_ge n 11069 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g9 g81 (by decide) p11059 rfl p10987 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g216 g288 (by decide) p10853 rfl p10781 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g121 (by decide) p11069 rfl p10949 rfl
          · rcases Nat.lt_or_ge n 11073 with r6 | l6
            · rcases Nat.lt_or_ge n 11072 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g432 g512 (by decide) p10639 rfl p10559 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p11071 rfl p11047 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g16 (by decide) p11069 rfl p11057 rfl
        · rcases Nat.lt_or_ge n 11077 with r5 | l5
          · rcases Nat.lt_or_ge n 11076 with r6 | l6
            · rcases Nat.lt_or_ge n 11075 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g27 g81 (by decide) p11047 rfl p10993 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p11071 rfl p11059 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g49 g343 (by decide) p11027 rfl p10733 rfl
          · rcases Nat.lt_or_ge n 11079 with r6 | l6
            · rcases Nat.lt_or_ge n 11078 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g128 (by decide) p11069 rfl p10949 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g121 (by decide) p11069 rfl p10957 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g8 g32 (by decide) p11071 rfl p11047 rfl
    · rcases Nat.lt_or_ge n 11093 with r3 | l3
      · rcases Nat.lt_or_ge n 11087 with r4 | l4
        · rcases Nat.lt_or_ge n 11084 with r5 | l5
          · rcases Nat.lt_or_ge n 11082 with r6 | l6
            · rcases Nat.lt_or_ge n 11081 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g9 g243 (by decide) p11071 rfl p10837 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g108 g144 (by decide) p10973 rfl p10937 rfl
            · rcases Nat.lt_or_ge n 11083 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g25 g125 (by decide) p11057 rfl p10957 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g36 g144 (by decide) p11047 rfl p10939 rfl
          · rcases Nat.lt_or_ge n 11086 with r6 | l6
            · rcases Nat.lt_or_ge n 11085 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g25 (by decide) p11083 rfl p11059 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g128 (by decide) p11069 rfl p10957 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g27 g225 (by decide) p11059 rfl p10861 rfl
        · rcases Nat.lt_or_ge n 11090 with r5 | l5
          · rcases Nat.lt_or_ge n 11089 with r6 | l6
            · rcases Nat.lt_or_ge n 11088 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g4 g16 (by decide) p11083 rfl p11071 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g289 (by decide) p11087 rfl p10799 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g32 g200 (by decide) p11057 rfl p10889 rfl
          · rcases Nat.lt_or_ge n 11092 with r6 | l6
            · rcases Nat.lt_or_ge n 11091 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g243 g361 (by decide) p10847 rfl p10729 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g8 (by decide) p11087 rfl p11083 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g9 g225 (by decide) p11083 rfl p10867 rfl
      · rcases Nat.lt_or_ge n 11099 with r4 | l4
        · rcases Nat.lt_or_ge n 11096 with r5 | l5
          · rcases Nat.lt_or_ge n 11095 with r6 | l6
            · rcases Nat.lt_or_ge n 11094 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g36 g100 (by decide) p11057 rfl p10993 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p11093 rfl p11069 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g36 (by decide) p11087 rfl p11059 rfl
          · rcases Nat.lt_or_ge n 11098 with r6 | l6
            · rcases Nat.lt_or_ge n 11097 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g25 (by decide) p11087 rfl p11071 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g484 (by decide) p11093 rfl p10613 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g27 g125 (by decide) p11071 rfl p10973 rfl
        · rcases Nat.lt_or_ge n 11102 with r5 | l5
          · rcases Nat.lt_or_ge n 11101 with r6 | l6
            · rcases Nat.lt_or_ge n 11100 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g16 g72 (by decide) p11083 rfl p11027 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g361 (by decide) p10979 rfl p10739 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g32 (by decide) p11093 rfl p11069 rfl
          · rcases Nat.lt_or_ge n 11104 with r6 | l6
            · rcases Nat.lt_or_ge n 11103 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g243 (by decide) p11093 rfl p10859 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g32 (by decide) p11087 rfl p11071 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g125 g243 (by decide) p10979 rfl p10861 rfl

private lemma c7 (n : ℕ) (hge : 10405 ≤ n) (l0 : 11105 ≤ n) (r0 : n < 11205) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 11155 with r1 | l1
  · rcases Nat.lt_or_ge n 11130 with r2 | l2
    · rcases Nat.lt_or_ge n 11118 with r3 | l3
      · rcases Nat.lt_or_ge n 11112 with r4 | l4
        · rcases Nat.lt_or_ge n 11109 with r5 | l5
          · rcases Nat.lt_or_ge n 11107 with r6 | l6
            · rcases Nat.lt_or_ge n 11106 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g36 g196 (by decide) p11069 rfl p10909 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g169 (by decide) p11057 rfl p10937 rfl
            · rcases Nat.lt_or_ge n 11108 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g36 g128 (by decide) p11071 rfl p10979 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g25 g49 (by decide) p11083 rfl p11059 rfl
          · rcases Nat.lt_or_ge n 11111 with r6 | l6
            · rcases Nat.lt_or_ge n 11110 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g200 (by decide) p11093 rfl p10909 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g243 (by decide) p11083 rfl p10867 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g64 g108 (by decide) p11047 rfl p11003 rfl
        · rcases Nat.lt_or_ge n 11115 with r5 | l5
          · rcases Nat.lt_or_ge n 11114 with r6 | l6
            · rcases Nat.lt_or_ge n 11113 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g125 (by decide) p11087 rfl p10987 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g324 g500 (by decide) p10789 rfl p10613 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g27 (by decide) p11113 rfl p11087 rfl
          · rcases Nat.lt_or_ge n 11117 with r6 | l6
            · rcases Nat.lt_or_ge n 11116 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g128 (by decide) p11083 rfl p10987 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g225 g2025 (by decide) p10891 rfl p9091 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g4 g144 (by decide) p11113 rfl p10973 rfl
      · rcases Nat.lt_or_ge n 11124 with r4 | l4
        · rcases Nat.lt_or_ge n 11121 with r5 | l5
          · rcases Nat.lt_or_ge n 11120 with r6 | l6
            · rcases Nat.lt_or_ge n 11119 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g1 g25 (by decide) p11117 rfl p11093 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g36 (by decide) p11087 rfl p11083 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g27 (by decide) p11119 rfl p11093 rfl
          · rcases Nat.lt_or_ge n 11123 with r6 | l6
            · rcases Nat.lt_or_ge n 11122 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g8 (by decide) p11117 rfl p11113 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g1331 (by decide) p11113 rfl p9791 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g36 (by decide) p11119 rfl p11087 rfl
        · rcases Nat.lt_or_ge n 11127 with r5 | l5
          · rcases Nat.lt_or_ge n 11126 with r6 | l6
            · rcases Nat.lt_or_ge n 11125 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g121 g343 (by decide) p11003 rfl p10781 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g32 (by decide) p11117 rfl p11093 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g169 (by decide) p11117 rfl p10957 rfl
          · rcases Nat.lt_or_ge n 11129 with r6 | l6
            · rcases Nat.lt_or_ge n 11128 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g100 (by decide) p11119 rfl p11027 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g81 (by decide) p11119 rfl p11047 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g16 g36 (by decide) p11113 rfl p11093 rfl
    · rcases Nat.lt_or_ge n 11143 with r3 | l3
      · rcases Nat.lt_or_ge n 11137 with r4 | l4
        · rcases Nat.lt_or_ge n 11134 with r5 | l5
          · rcases Nat.lt_or_ge n 11132 with r6 | l6
            · rcases Nat.lt_or_ge n 11131 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g529 g841 (by decide) p10601 rfl p10289 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g128 (by decide) p11059 rfl p11003 rfl
            · rcases Nat.lt_or_ge n 11133 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g1 g49 (by decide) p11131 rfl p11083 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g16 g64 (by decide) p11117 rfl p11069 rfl
          · rcases Nat.lt_or_ge n 11136 with r6 | l6
            · rcases Nat.lt_or_ge n 11135 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g225 g243 (by decide) p10909 rfl p10891 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p11131 rfl p11119 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g49 g289 (by decide) p11087 rfl p10847 rfl
        · rcases Nat.lt_or_ge n 11140 with r5 | l5
          · rcases Nat.lt_or_ge n 11139 with r6 | l6
            · rcases Nat.lt_or_ge n 11138 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g144 g200 (by decide) p10993 rfl p10937 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g81 (by decide) p11113 rfl p11057 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g200 (by decide) p11131 rfl p10939 rfl
          · rcases Nat.lt_or_ge n 11142 with r6 | l6
            · rcases Nat.lt_or_ge n 11141 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g27 (by decide) p11131 rfl p11113 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g288 (by decide) p11069 rfl p10853 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g25 g49 (by decide) p11117 rfl p11093 rfl
      · rcases Nat.lt_or_ge n 11149 with r4 | l4
        · rcases Nat.lt_or_ge n 11146 with r5 | l5
          · rcases Nat.lt_or_ge n 11145 with r6 | l6
            · rcases Nat.lt_or_ge n 11144 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g72 g432 (by decide) p11071 rfl p10711 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g27 (by decide) p11119 rfl p11117 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g32 g196 (by decide) p11113 rfl p10949 rfl
          · rcases Nat.lt_or_ge n 11148 with r6 | l6
            · rcases Nat.lt_or_ge n 11147 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g243 (by decide) p11119 rfl p10903 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g64 (by decide) p11131 rfl p11083 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g121 g169 (by decide) p11027 rfl p10979 rfl
        · rcases Nat.lt_or_ge n 11152 with r5 | l5
          · rcases Nat.lt_or_ge n 11151 with r6 | l6
            · rcases Nat.lt_or_ge n 11150 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g32 g36 (by decide) p11117 rfl p11113 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g81 (by decide) p11149 rfl p11069 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g32 g64 (by decide) p11119 rfl p11087 rfl
          · rcases Nat.lt_or_ge n 11154 with r6 | l6
            · rcases Nat.lt_or_ge n 11153 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g125 (by decide) p11071 rfl p11027 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g36 (by decide) p11149 rfl p11117 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g625 g841 (by decide) p10529 rfl p10313 rfl
  · rcases Nat.lt_or_ge n 11180 with r2 | l2
    · rcases Nat.lt_or_ge n 11168 with r3 | l3
      · rcases Nat.lt_or_ge n 11162 with r4 | l4
        · rcases Nat.lt_or_ge n 11159 with r5 | l5
          · rcases Nat.lt_or_ge n 11157 with r6 | l6
            · rcases Nat.lt_or_ge n 11156 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g36 g72 (by decide) p11119 rfl p11083 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g169 (by decide) p11131 rfl p10987 rfl
            · rcases Nat.lt_or_ge n 11158 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g8 g64 (by decide) p11149 rfl p11093 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g9 g27 (by decide) p11149 rfl p11131 rfl
          · rcases Nat.lt_or_ge n 11161 with r6 | l6
            · rcases Nat.lt_or_ge n 11160 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g72 g100 (by decide) p11087 rfl p11059 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g361 (by decide) p11159 rfl p10799 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g324 g432 (by decide) p10837 rfl p10729 rfl
        · rcases Nat.lt_or_ge n 11165 with r5 | l5
          · rcases Nat.lt_or_ge n 11164 with r6 | l6
            · rcases Nat.lt_or_ge n 11163 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g49 (by decide) p11161 rfl p11113 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g32 (by decide) p11159 rfl p11131 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g81 g225 (by decide) p11083 rfl p10939 rfl
          · rcases Nat.lt_or_ge n 11167 with r6 | l6
            · rcases Nat.lt_or_ge n 11166 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g16 (by decide) p11161 rfl p11149 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g1225 (by decide) p11117 rfl p9941 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g8 g36 (by decide) p11159 rfl p11131 rfl
      · rcases Nat.lt_or_ge n 11174 with r4 | l4
        · rcases Nat.lt_or_ge n 11171 with r5 | l5
          · rcases Nat.lt_or_ge n 11170 with r6 | l6
            · rcases Nat.lt_or_ge n 11169 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g9 g49 (by decide) p11159 rfl p11119 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g100 (by decide) p11161 rfl p11069 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g441 (by decide) p11161 rfl p10729 rfl
          · rcases Nat.lt_or_ge n 11173 with r6 | l6
            · rcases Nat.lt_or_ge n 11172 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g100 g144 (by decide) p11071 rfl p11027 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g125 (by decide) p11171 rfl p11047 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g200 g216 (by decide) p10973 rfl p10957 rfl
        · rcases Nat.lt_or_ge n 11177 with r5 | l5
          · rcases Nat.lt_or_ge n 11176 with r6 | l6
            · rcases Nat.lt_or_ge n 11175 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g25 (by decide) p11173 rfl p11149 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p11171 rfl p11159 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g675 (by decide) p11149 rfl p10501 rfl
          · rcases Nat.lt_or_ge n 11179 with r6 | l6
            · rcases Nat.lt_or_ge n 11178 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g16 (by decide) p11173 rfl p11161 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g121 (by decide) p11177 rfl p11057 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g8 g108 (by decide) p11171 rfl p11071 rfl
    · rcases Nat.lt_or_ge n 11193 with r3 | l3
      · rcases Nat.lt_or_ge n 11187 with r4 | l4
        · rcases Nat.lt_or_ge n 11184 with r5 | l5
          · rcases Nat.lt_or_ge n 11182 with r6 | l6
            · rcases Nat.lt_or_ge n 11181 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g9 g49 (by decide) p11171 rfl p11131 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g8 (by decide) p11177 rfl p11173 rfl
            · rcases Nat.lt_or_ge n 11183 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g9 g125 (by decide) p11173 rfl p11057 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g64 g100 (by decide) p11119 rfl p11083 rfl
          · rcases Nat.lt_or_ge n 11186 with r6 | l6
            · rcases Nat.lt_or_ge n 11185 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g125 (by decide) p11159 rfl p11059 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g36 (by decide) p11177 rfl p11149 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g25 (by decide) p11177 rfl p11161 rfl
        · rcases Nat.lt_or_ge n 11190 with r5 | l5
          · rcases Nat.lt_or_ge n 11189 with r6 | l6
            · rcases Nat.lt_or_ge n 11188 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g16 g100 (by decide) p11171 rfl p11087 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g675 (by decide) p11161 rfl p10513 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g72 (by decide) p11173 rfl p11117 rfl
          · rcases Nat.lt_or_ge n 11192 with r6 | l6
            · rcases Nat.lt_or_ge n 11191 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g121 g343 (by decide) p11069 rfl p10847 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g72 (by decide) p11159 rfl p11119 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g121 g243 (by decide) p11071 rfl p10949 rfl
      · rcases Nat.lt_or_ge n 11199 with r4 | l4
        · rcases Nat.lt_or_ge n 11196 with r5 | l5
          · rcases Nat.lt_or_ge n 11195 with r6 | l6
            · rcases Nat.lt_or_ge n 11194 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g16 g32 (by decide) p11177 rfl p11161 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g81 g125 (by decide) p11113 rfl p11069 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g36 g64 (by decide) p11159 rfl p11131 rfl
          · rcases Nat.lt_or_ge n 11198 with r6 | l6
            · rcases Nat.lt_or_ge n 11197 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g125 (by decide) p11171 rfl p11071 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g128 (by decide) p11161 rfl p11069 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g25 (by decide) p11197 rfl p11173 rfl
        · rcases Nat.lt_or_ge n 11202 with r5 | l5
          · rcases Nat.lt_or_ge n 11201 with r6 | l6
            · rcases Nat.lt_or_ge n 11200 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g128 g196 (by decide) p11071 rfl p11003 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p11173 rfl p11119 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g108 (by decide) p11197 rfl p11093 rfl
          · rcases Nat.lt_or_ge n 11204 with r6 | l6
            · rcases Nat.lt_or_ge n 11203 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g343 (by decide) p11177 rfl p10859 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g72 (by decide) p11171 rfl p11131 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g27 g121 (by decide) p11177 rfl p11083 rfl

private lemma c8 (n : ℕ) (hge : 10405 ≤ n) (l0 : 11205 ≤ n) (r0 : n < 11305) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 11255 with r1 | l1
  · rcases Nat.lt_or_ge n 11230 with r2 | l2
    · rcases Nat.lt_or_ge n 11218 with r3 | l3
      · rcases Nat.lt_or_ge n 11212 with r4 | l4
        · rcases Nat.lt_or_ge n 11209 with r5 | l5
          · rcases Nat.lt_or_ge n 11207 with r6 | l6
            · rcases Nat.lt_or_ge n 11206 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g8 g32 (by decide) p11197 rfl p11173 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g675 (by decide) p11197 rfl p10531 rfl
            · rcases Nat.lt_or_ge n 11208 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g36 g324 (by decide) p11171 rfl p10883 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g49 g121 (by decide) p11159 rfl p11087 rfl
          · rcases Nat.lt_or_ge n 11211 with r6 | l6
            · rcases Nat.lt_or_ge n 11210 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g36 (by decide) p11177 rfl p11173 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g343 (by decide) p11161 rfl p10867 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g128 g500 (by decide) p11083 rfl p10711 rfl
        · rcases Nat.lt_or_ge n 11215 with r5 | l5
          · rcases Nat.lt_or_ge n 11214 with r6 | l6
            · rcases Nat.lt_or_ge n 11213 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g81 g125 (by decide) p11131 rfl p11087 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g36 (by decide) p11197 rfl p11177 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g121 (by decide) p11213 rfl p11093 rfl
          · rcases Nat.lt_or_ge n 11217 with r6 | l6
            · rcases Nat.lt_or_ge n 11216 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g128 g144 (by decide) p11087 rfl p11071 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g169 g243 (by decide) p11047 rfl p10973 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g4 g100 (by decide) p11213 rfl p11117 rfl
      · rcases Nat.lt_or_ge n 11224 with r4 | l4
        · rcases Nat.lt_or_ge n 11221 with r5 | l5
          · rcases Nat.lt_or_ge n 11220 with r6 | l6
            · rcases Nat.lt_or_ge n 11219 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g125 g225 (by decide) p11093 rfl p10993 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g100 g216 (by decide) p11119 rfl p11003 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g49 g361 (by decide) p11171 rfl p10859 rfl
          · rcases Nat.lt_or_ge n 11223 with r6 | l6
            · rcases Nat.lt_or_ge n 11222 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g72 (by decide) p11213 rfl p11149 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g25 (by decide) p11213 rfl p11197 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g64 g196 (by decide) p11159 rfl p11027 rfl
        · rcases Nat.lt_or_ge n 11227 with r5 | l5
          · rcases Nat.lt_or_ge n 11226 with r6 | l6
            · rcases Nat.lt_or_ge n 11225 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g27 g1125 (by decide) p11197 rfl p10099 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g108 (by decide) p11161 rfl p11117 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g49 g169 (by decide) p11177 rfl p11057 rfl
          · rcases Nat.lt_or_ge n 11229 with r6 | l6
            · rcases Nat.lt_or_ge n 11228 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g108 g144 (by decide) p11119 rfl p11083 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g169 g225 (by decide) p11059 rfl p11003 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g16 g32 (by decide) p11213 rfl p11197 rfl
    · rcases Nat.lt_or_ge n 11243 with r3 | l3
      · rcases Nat.lt_or_ge n 11237 with r4 | l4
        · rcases Nat.lt_or_ge n 11234 with r5 | l5
          · rcases Nat.lt_or_ge n 11232 with r6 | l6
            · rcases Nat.lt_or_ge n 11231 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g81 g243 (by decide) p11149 rfl p10987 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g100 (by decide) p11159 rfl p11131 rfl
            · rcases Nat.lt_or_ge n 11233 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g343 g625 (by decide) p10889 rfl p10607 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g36 g72 (by decide) p11197 rfl p11161 rfl
          · rcases Nat.lt_or_ge n 11236 with r6 | l6
            · rcases Nat.lt_or_ge n 11235 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g121 g343 (by decide) p11113 rfl p10891 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g256 (by decide) p11171 rfl p10979 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g243 g1125 (by decide) p10993 rfl p10111 rfl
        · rcases Nat.lt_or_ge n 11240 with r5 | l5
          · rcases Nat.lt_or_ge n 11239 with r6 | l6
            · rcases Nat.lt_or_ge n 11238 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g64 g144 (by decide) p11173 rfl p11093 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g121 (by decide) p11213 rfl p11117 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g108 g392 (by decide) p11131 rfl p10847 rfl
          · rcases Nat.lt_or_ge n 11242 with r6 | l6
            · rcases Nat.lt_or_ge n 11241 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g27 (by decide) p11239 rfl p11213 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g128 (by decide) p11177 rfl p11113 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g81 g125 (by decide) p11161 rfl p11117 rfl
      · rcases Nat.lt_or_ge n 11249 with r4 | l4
        · rcases Nat.lt_or_ge n 11246 with r5 | l5
          · rcases Nat.lt_or_ge n 11245 with r6 | l6
            · rcases Nat.lt_or_ge n 11244 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g72 (by decide) p11239 rfl p11171 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g125 (by decide) p11243 rfl p11119 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g32 g72 (by decide) p11213 rfl p11173 rfl
          · rcases Nat.lt_or_ge n 11248 with r6 | l6
            · rcases Nat.lt_or_ge n 11247 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g49 g243 (by decide) p11197 rfl p11003 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g8 (by decide) p11243 rfl p11239 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g1089 (by decide) p11239 rfl p10159 rfl
        · rcases Nat.lt_or_ge n 11252 with r5 | l5
          · rcases Nat.lt_or_ge n 11251 with r6 | l6
            · rcases Nat.lt_or_ge n 11250 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g36 g72 (by decide) p11213 rfl p11177 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g361 g961 (by decide) p10889 rfl p10289 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g392 (by decide) p11243 rfl p10859 rfl
          · rcases Nat.lt_or_ge n 11254 with r6 | l6
            · rcases Nat.lt_or_ge n 11253 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g9 (by decide) p11251 rfl p11243 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g196 g392 (by decide) p11057 rfl p10861 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g81 g1323 (by decide) p11173 rfl p9931 rfl
  · rcases Nat.lt_or_ge n 11280 with r2 | l2
    · rcases Nat.lt_or_ge n 11268 with r3 | l3
      · rcases Nat.lt_or_ge n 11262 with r4 | l4
        · rcases Nat.lt_or_ge n 11259 with r5 | l5
          · rcases Nat.lt_or_ge n 11257 with r6 | l6
            · rcases Nat.lt_or_ge n 11256 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g4 g16 (by decide) p11251 rfl p11239 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g169 (by decide) p11131 rfl p11087 rfl
            · rcases Nat.lt_or_ge n 11258 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g108 g144 (by decide) p11149 rfl p11113 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g1 g81 (by decide) p11257 rfl p11177 rfl
          · rcases Nat.lt_or_ge n 11261 with r6 | l6
            · rcases Nat.lt_or_ge n 11260 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g16 (by decide) p11251 rfl p11243 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g729 (by decide) p11251 rfl p10531 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g64 (by decide) p11257 rfl p11197 rfl
        · rcases Nat.lt_or_ge n 11265 with r5 | l5
          · rcases Nat.lt_or_ge n 11264 with r6 | l6
            · rcases Nat.lt_or_ge n 11263 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g49 (by decide) p11261 rfl p11213 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g144 g216 (by decide) p11119 rfl p11047 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g361 (by decide) p11239 rfl p10903 rfl
          · rcases Nat.lt_or_ge n 11267 with r6 | l6
            · rcases Nat.lt_or_ge n 11266 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g8 (by decide) p11261 rfl p11257 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p11257 rfl p11239 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g16 g108 (by decide) p11251 rfl p11159 rfl
      · rcases Nat.lt_or_ge n 11274 with r4 | l4
        · rcases Nat.lt_or_ge n 11271 with r5 | l5
          · rcases Nat.lt_or_ge n 11270 with r6 | l6
            · rcases Nat.lt_or_ge n 11269 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g25 g289 (by decide) p11243 rfl p10979 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g72 (by decide) p11261 rfl p11197 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g27 (by decide) p11261 rfl p11243 rfl
          · rcases Nat.lt_or_ge n 11273 with r6 | l6
            · rcases Nat.lt_or_ge n 11272 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g100 (by decide) p11239 rfl p11171 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g225 g441 (by decide) p11047 rfl p10831 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g16 g100 (by decide) p11257 rfl p11173 rfl
        · rcases Nat.lt_or_ge n 11277 with r5 | l5
          · rcases Nat.lt_or_ge n 11276 with r6 | l6
            · rcases Nat.lt_or_ge n 11275 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g125 (by decide) p11273 rfl p11149 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g36 (by decide) p11243 rfl p11239 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g289 (by decide) p11251 rfl p10987 rfl
          · rcases Nat.lt_or_ge n 11279 with r6 | l6
            · rcases Nat.lt_or_ge n 11278 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g16 (by decide) p11273 rfl p11261 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p11251 rfl p11197 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g36 g108 (by decide) p11243 rfl p11171 rfl
    · rcases Nat.lt_or_ge n 11293 with r3 | l3
      · rcases Nat.lt_or_ge n 11287 with r4 | l4
        · rcases Nat.lt_or_ge n 11284 with r5 | l5
          · rcases Nat.lt_or_ge n 11282 with r6 | l6
            · rcases Nat.lt_or_ge n 11281 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g1 g121 (by decide) p11279 rfl p11159 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g108 (by decide) p11273 rfl p11173 rfl
            · rcases Nat.lt_or_ge n 11283 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g9 g25 (by decide) p11273 rfl p11257 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g4 g32 (by decide) p11279 rfl p11251 rfl
          · rcases Nat.lt_or_ge n 11286 with r6 | l6
            · rcases Nat.lt_or_ge n 11285 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g125 (by decide) p11257 rfl p11159 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g108 (by decide) p11213 rfl p11177 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g25 g125 (by decide) p11261 rfl p11161 rfl
        · rcases Nat.lt_or_ge n 11290 with r5 | l5
          · rcases Nat.lt_or_ge n 11289 with r6 | l6
            · rcases Nat.lt_or_ge n 11288 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g36 (by decide) p11279 rfl p11251 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g9 (by decide) p11287 rfl p11279 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g32 (by decide) p11273 rfl p11257 rfl
          · rcases Nat.lt_or_ge n 11292 with r6 | l6
            · rcases Nat.lt_or_ge n 11291 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g243 g1323 (by decide) p11047 rfl p9967 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g288 (by decide) p11287 rfl p11003 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g49 g121 (by decide) p11243 rfl p11171 rfl
      · rcases Nat.lt_or_ge n 11299 with r4 | l4
        · rcases Nat.lt_or_ge n 11296 with r5 | l5
          · rcases Nat.lt_or_ge n 11295 with r6 | l6
            · rcases Nat.lt_or_ge n 11294 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g32 g36 (by decide) p11261 rfl p11257 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g81 g121 (by decide) p11213 rfl p11173 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g16 (by decide) p11287 rfl p11279 rfl
          · rcases Nat.lt_or_ge n 11298 with r6 | l6
            · rcases Nat.lt_or_ge n 11297 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g125 (by decide) p11287 rfl p11171 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g100 (by decide) p11261 rfl p11197 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g25 g121 (by decide) p11273 rfl p11177 rfl
        · rcases Nat.lt_or_ge n 11302 with r5 | l5
          · rcases Nat.lt_or_ge n 11301 with r6 | l6
            · rcases Nat.lt_or_ge n 11300 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g128 g216 (by decide) p11171 rfl p11083 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g27 (by decide) p11299 rfl p11273 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g128 g392 (by decide) p11173 rfl p10909 rfl
          · rcases Nat.lt_or_ge n 11304 with r6 | l6
            · rcases Nat.lt_or_ge n 11303 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g125 g243 (by decide) p11177 rfl p11059 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p11299 rfl p11287 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g25 g841 (by decide) p11279 rfl p10463 rfl

private lemma c9 (n : ℕ) (hge : 10405 ≤ n) (l0 : 11305 ≤ n) (r0 : n < 11405) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 11355 with r1 | l1
  · rcases Nat.lt_or_ge n 11330 with r2 | l2
    · rcases Nat.lt_or_ge n 11318 with r3 | l3
      · rcases Nat.lt_or_ge n 11312 with r4 | l4
        · rcases Nat.lt_or_ge n 11309 with r5 | l5
          · rcases Nat.lt_or_ge n 11307 with r6 | l6
            · rcases Nat.lt_or_ge n 11306 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g32 g108 (by decide) p11273 rfl p11197 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g49 (by decide) p11279 rfl p11257 rfl
            · rcases Nat.lt_or_ge n 11308 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g8 g64 (by decide) p11299 rfl p11243 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g9 g225 (by decide) p11299 rfl p11083 rfl
          · rcases Nat.lt_or_ge n 11311 with r6 | l6
            · rcases Nat.lt_or_ge n 11310 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g36 g196 (by decide) p11273 rfl p11113 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g361 (by decide) p11261 rfl p10949 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g32 g72 (by decide) p11279 rfl p11239 rfl
        · rcases Nat.lt_or_ge n 11315 with r5 | l5
          · rcases Nat.lt_or_ge n 11314 with r6 | l6
            · rcases Nat.lt_or_ge n 11313 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g25 (by decide) p11311 rfl p11287 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g100 g196 (by decide) p11213 rfl p11117 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g243 (by decide) p11287 rfl p11071 rfl
          · rcases Nat.lt_or_ge n 11317 with r6 | l6
            · rcases Nat.lt_or_ge n 11316 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g16 (by decide) p11311 rfl p11299 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g289 g343 (by decide) p11027 rfl p10973 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g144 g200 (by decide) p11173 rfl p11117 rfl
      · rcases Nat.lt_or_ge n 11324 with r4 | l4
        · rcases Nat.lt_or_ge n 11321 with r5 | l5
          · rcases Nat.lt_or_ge n 11320 with r6 | l6
            · rcases Nat.lt_or_ge n 11319 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g1 g121 (by decide) p11317 rfl p11197 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g32 (by decide) p11311 rfl p11287 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g81 (by decide) p11311 rfl p11239 rfl
          · rcases Nat.lt_or_ge n 11323 with r6 | l6
            · rcases Nat.lt_or_ge n 11322 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g64 (by decide) p11317 rfl p11257 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g49 (by decide) p11321 rfl p11273 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g36 g72 (by decide) p11287 rfl p11251 rfl
        · rcases Nat.lt_or_ge n 11327 with r5 | l5
          · rcases Nat.lt_or_ge n 11326 with r6 | l6
            · rcases Nat.lt_or_ge n 11325 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g81 (by decide) p11299 rfl p11243 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g8 (by decide) p11321 rfl p11317 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g27 (by decide) p11317 rfl p11299 rfl
          · rcases Nat.lt_or_ge n 11329 with r6 | l6
            · rcases Nat.lt_or_ge n 11328 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g196 (by decide) p11311 rfl p11131 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g169 (by decide) p11279 rfl p11159 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g8 g72 (by decide) p11321 rfl p11257 rfl
    · rcases Nat.lt_or_ge n 11343 with r3 | l3
      · rcases Nat.lt_or_ge n 11337 with r4 | l4
        · rcases Nat.lt_or_ge n 11334 with r5 | l5
          · rcases Nat.lt_or_ge n 11332 with r6 | l6
            · rcases Nat.lt_or_ge n 11331 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g1 g9 (by decide) p11329 rfl p11321 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g200 (by decide) p11299 rfl p11131 rfl
            · rcases Nat.lt_or_ge n 11333 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g81 g441 (by decide) p11251 rfl p10891 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g4 g16 (by decide) p11329 rfl p11317 rfl
          · rcases Nat.lt_or_ge n 11336 with r6 | l6
            · rcases Nat.lt_or_ge n 11335 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g121 g361 (by decide) p11213 rfl p10973 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g216 (by decide) p11299 rfl p11119 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g25 g49 (by decide) p11311 rfl p11287 rfl
        · rcases Nat.lt_or_ge n 11340 with r5 | l5
          · rcases Nat.lt_or_ge n 11339 with r6 | l6
            · rcases Nat.lt_or_ge n 11338 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g16 (by decide) p11329 rfl p11321 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p11329 rfl p11311 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g100 g256 (by decide) p11239 rfl p11083 rfl
          · rcases Nat.lt_or_ge n 11342 with r6 | l6
            · rcases Nat.lt_or_ge n 11341 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g169 g361 (by decide) p11171 rfl p10979 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g128 g144 (by decide) p11213 rfl p11197 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g25 g81 (by decide) p11317 rfl p11261 rfl
      · rcases Nat.lt_or_ge n 11349 with r4 | l4
        · rcases Nat.lt_or_ge n 11346 with r5 | l5
          · rcases Nat.lt_or_ge n 11345 with r6 | l6
            · rcases Nat.lt_or_ge n 11344 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g32 g64 (by decide) p11311 rfl p11279 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g225 (by decide) p11317 rfl p11119 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g72 (by decide) p11329 rfl p11273 rfl
          · rcases Nat.lt_or_ge n 11348 with r6 | l6
            · rcases Nat.lt_or_ge n 11347 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g169 (by decide) p11321 rfl p11177 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g108 (by decide) p11311 rfl p11239 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g27 g49 (by decide) p11321 rfl p11299 rfl
        · rcases Nat.lt_or_ge n 11352 with r5 | l5
          · rcases Nat.lt_or_ge n 11351 with r6 | l6
            · rcases Nat.lt_or_ge n 11350 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g32 g200 (by decide) p11317 rfl p11149 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g441 g1521 (by decide) p10909 rfl p9829 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g64 g72 (by decide) p11287 rfl p11279 rfl
          · rcases Nat.lt_or_ge n 11354 with r6 | l6
            · rcases Nat.lt_or_ge n 11353 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g961 (by decide) p11351 rfl p10391 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g36 (by decide) p11321 rfl p11317 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g1 g25 (by decide) p11353 rfl p11329 rfl
  · rcases Nat.lt_or_ge n 11380 with r2 | l2
    · rcases Nat.lt_or_ge n 11368 with r3 | l3
      · rcases Nat.lt_or_ge n 11362 with r4 | l4
        · rcases Nat.lt_or_ge n 11359 with r5 | l5
          · rcases Nat.lt_or_ge n 11357 with r6 | l6
            · rcases Nat.lt_or_ge n 11356 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g4 g196 (by decide) p11351 rfl p11159 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g225 (by decide) p11329 rfl p11131 rfl
            · rcases Nat.lt_or_ge n 11358 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g4 g36 (by decide) p11353 rfl p11321 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g289 g625 (by decide) p11069 rfl p10733 rfl
          · rcases Nat.lt_or_ge n 11361 with r6 | l6
            · rcases Nat.lt_or_ge n 11360 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g72 (by decide) p11351 rfl p11287 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g49 (by decide) p11351 rfl p11311 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g8 g32 (by decide) p11353 rfl p11329 rfl
        · rcases Nat.lt_or_ge n 11365 with r5 | l5
          · rcases Nat.lt_or_ge n 11364 with r6 | l6
            · rcases Nat.lt_or_ge n 11363 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g9 g243 (by decide) p11353 rfl p11119 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g676 (by decide) p11299 rfl p10687 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g121 g125 (by decide) p11243 rfl p11239 rfl
          · rcases Nat.lt_or_ge n 11367 with r6 | l6
            · rcases Nat.lt_or_ge n 11366 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g36 g108 (by decide) p11329 rfl p11257 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g169 (by decide) p11317 rfl p11197 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g16 g128 (by decide) p11351 rfl p11239 rfl
      · rcases Nat.lt_or_ge n 11374 with r4 | l4
        · rcases Nat.lt_or_ge n 11371 with r5 | l5
          · rcases Nat.lt_or_ge n 11370 with r6 | l6
            · rcases Nat.lt_or_ge n 11369 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g81 g125 (by decide) p11287 rfl p11243 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g108 (by decide) p11353 rfl p11261 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g49 (by decide) p11369 rfl p11321 rfl
          · rcases Nat.lt_or_ge n 11373 with r6 | l6
            · rcases Nat.lt_or_ge n 11372 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g72 g128 (by decide) p11299 rfl p11243 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g289 (by decide) p11251 rfl p11083 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g100 (by decide) p11369 rfl p11273 rfl
        · rcases Nat.lt_or_ge n 11377 with r5 | l5
          · rcases Nat.lt_or_ge n 11376 with r6 | l6
            · rcases Nat.lt_or_ge n 11375 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g225 g243 (by decide) p11149 rfl p11131 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g216 (by decide) p11311 rfl p11159 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g125 (by decide) p11351 rfl p11251 rfl
          · rcases Nat.lt_or_ge n 11379 with r6 | l6
            · rcases Nat.lt_or_ge n 11378 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g200 (by decide) p11369 rfl p11177 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g25 (by decide) p11369 rfl p11353 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g100 g128 (by decide) p11279 rfl p11251 rfl
    · rcases Nat.lt_or_ge n 11393 with r3 | l3
      · rcases Nat.lt_or_ge n 11387 with r4 | l4
        · rcases Nat.lt_or_ge n 11384 with r5 | l5
          · rcases Nat.lt_or_ge n 11382 with r6 | l6
            · rcases Nat.lt_or_ge n 11381 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g27 g81 (by decide) p11353 rfl p11299 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g108 (by decide) p11317 rfl p11273 rfl
            · rcases Nat.lt_or_ge n 11383 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g121 g125 (by decide) p11261 rfl p11257 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g32 g72 (by decide) p11351 rfl p11311 rfl
          · rcases Nat.lt_or_ge n 11386 with r6 | l6
            · rcases Nat.lt_or_ge n 11385 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g225 (by decide) p11383 rfl p11159 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g32 (by decide) p11369 rfl p11353 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g125 g225 (by decide) p11261 rfl p11161 rfl
        · rcases Nat.lt_or_ge n 11390 with r5 | l5
          · rcases Nat.lt_or_ge n 11389 with r6 | l6
            · rcases Nat.lt_or_ge n 11388 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g4 g36 (by decide) p11383 rfl p11351 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g361 g529 (by decide) p11027 rfl p10859 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g36 g72 (by decide) p11353 rfl p11317 rfl
          · rcases Nat.lt_or_ge n 11392 with r6 | l6
            · rcases Nat.lt_or_ge n 11391 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g343 g441 (by decide) p11047 rfl p10949 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g500 (by decide) p11383 rfl p10891 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g9 g81 (by decide) p11383 rfl p11311 rfl
      · rcases Nat.lt_or_ge n 11399 with r4 | l4
        · rcases Nat.lt_or_ge n 11396 with r5 | l5
          · rcases Nat.lt_or_ge n 11395 with r6 | l6
            · rcases Nat.lt_or_ge n 11394 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g64 g72 (by decide) p11329 rfl p11321 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p11393 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g108 g144 (by decide) p11287 rfl p11251 rfl
          · rcases Nat.lt_or_ge n 11398 with r6 | l6
            · rcases Nat.lt_or_ge n 11397 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g225 (by decide) p11369 rfl p11171 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g200 (by decide) p11393 rfl p11197 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g81 g125 (by decide) p11317 rfl p11273 rfl
        · rcases Nat.lt_or_ge n 11402 with r5 | l5
          · rcases Nat.lt_or_ge n 11401 with r6 | l6
            · rcases Nat.lt_or_ge n 11400 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g16 g100 (by decide) p11383 rfl p11299 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g49 (by decide) p11399 rfl p11351 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g32 (by decide) p11393 rfl p11369 rfl
          · rcases Nat.lt_or_ge n 11404 with r6 | l6
            · rcases Nat.lt_or_ge n 11403 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g49 (by decide) p11393 rfl p11353 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g400 (by decide) p11399 rfl p11003 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g125 g243 (by decide) p11279 rfl p11161 rfl

private lemma c10 (n : ℕ) (hge : 10405 ≤ n) (l0 : 11405 ≤ n) (r0 : n < 11505) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 11455 with r1 | l1
  · rcases Nat.lt_or_ge n 11430 with r2 | l2
    · rcases Nat.lt_or_ge n 11418 with r3 | l3
      · rcases Nat.lt_or_ge n 11412 with r4 | l4
        · rcases Nat.lt_or_ge n 11409 with r5 | l5
          · rcases Nat.lt_or_ge n 11407 with r6 | l6
            · rcases Nat.lt_or_ge n 11406 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g36 g144 (by decide) p11369 rfl p11261 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g289 g625 (by decide) p11117 rfl p10781 rfl
            · rcases Nat.lt_or_ge n 11408 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g8 g108 (by decide) p11399 rfl p11299 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g9 g25 (by decide) p11399 rfl p11383 rfl
          · rcases Nat.lt_or_ge n 11411 with r6 | l6
            · rcases Nat.lt_or_ge n 11410 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g196 (by decide) p11393 rfl p11213 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p11383 rfl p11329 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g100 g324 (by decide) p11311 rfl p11087 rfl
        · rcases Nat.lt_or_ge n 11415 with r5 | l5
          · rcases Nat.lt_or_ge n 11414 with r6 | l6
            · rcases Nat.lt_or_ge n 11413 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g125 (by decide) p11411 rfl p11287 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g200 g216 (by decide) p11213 rfl p11197 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g243 g343 (by decide) p11171 rfl p11071 rfl
          · rcases Nat.lt_or_ge n 11417 with r6 | l6
            · rcases Nat.lt_or_ge n 11416 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g16 (by decide) p11411 rfl p11399 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g243 g729 (by decide) p11173 rfl p10687 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g64 g100 (by decide) p11353 rfl p11317 rfl
      · rcases Nat.lt_or_ge n 11424 with r4 | l4
        · rcases Nat.lt_or_ge n 11421 with r5 | l5
          · rcases Nat.lt_or_ge n 11420 with r6 | l6
            · rcases Nat.lt_or_ge n 11419 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g25 g49 (by decide) p11393 rfl p11369 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g36 (by decide) p11411 rfl p11383 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g27 (by decide) p11411 rfl p11393 rfl
          · rcases Nat.lt_or_ge n 11423 with r6 | l6
            · rcases Nat.lt_or_ge n 11422 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g100 g484 (by decide) p11321 rfl p10937 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g225 g1089 (by decide) p11197 rfl p10333 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g72 g144 (by decide) p11351 rfl p11279 rfl
        · rcases Nat.lt_or_ge n 11427 with r5 | l5
          · rcases Nat.lt_or_ge n 11426 with r6 | l6
            · rcases Nat.lt_or_ge n 11425 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1 g25 (by decide) p11423 rfl p11399 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g72 (by decide) p11393 rfl p11353 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g169 (by decide) p11399 rfl p11257 rfl
          · rcases Nat.lt_or_ge n 11429 with r6 | l6
            · rcases Nat.lt_or_ge n 11428 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g16 (by decide) p11423 rfl p11411 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g441 g675 (by decide) p10987 rfl p10753 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g36 g100 (by decide) p11393 rfl p11329 rfl
    · rcases Nat.lt_or_ge n 11443 with r3 | l3
      · rcases Nat.lt_or_ge n 11437 with r4 | l4
        · rcases Nat.lt_or_ge n 11434 with r5 | l5
          · rcases Nat.lt_or_ge n 11432 with r6 | l6
            · rcases Nat.lt_or_ge n 11431 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g169 g343 (by decide) p11261 rfl p11087 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g32 (by decide) p11423 rfl p11399 rfl
            · rcases Nat.lt_or_ge n 11433 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g9 g49 (by decide) p11423 rfl p11383 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g64 g256 (by decide) p11369 rfl p11177 rfl
          · rcases Nat.lt_or_ge n 11436 with r6 | l6
            · rcases Nat.lt_or_ge n 11435 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g441 (by decide) p11353 rfl p10993 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g196 (by decide) p11399 rfl p11239 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g25 g125 (by decide) p11411 rfl p11311 rfl
        · rcases Nat.lt_or_ge n 11440 with r5 | l5
          · rcases Nat.lt_or_ge n 11439 with r6 | l6
            · rcases Nat.lt_or_ge n 11438 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g108 g288 (by decide) p11329 rfl p11149 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g27 (by decide) p11437 rfl p11411 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g128 (by decide) p11423 rfl p11311 rfl
          · rcases Nat.lt_or_ge n 11442 with r6 | l6
            · rcases Nat.lt_or_ge n 11441 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g243 g729 (by decide) p11197 rfl p10711 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g72 (by decide) p11437 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g49 g121 (by decide) p11393 rfl p11321 rfl
      · rcases Nat.lt_or_ge n 11449 with r4 | l4
        · rcases Nat.lt_or_ge n 11446 with r5 | l5
          · rcases Nat.lt_or_ge n 11445 with r6 | l6
            · rcases Nat.lt_or_ge n 11444 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g32 g144 (by decide) p11411 rfl p11299 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g361 (by decide) p11443 rfl p11083 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g128 (by decide) p11437 rfl p11317 rfl
          · rcases Nat.lt_or_ge n 11448 with r6 | l6
            · rcases Nat.lt_or_ge n 11447 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g125 (by decide) p11437 rfl p11321 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g36 (by decide) p11443 rfl p11411 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g25 (by decide) p11447 rfl p11423 rfl
        · rcases Nat.lt_or_ge n 11452 with r5 | l5
          · rcases Nat.lt_or_ge n 11451 with r6 | l6
            · rcases Nat.lt_or_ge n 11450 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g128 g288 (by decide) p11321 rfl p11161 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p11423 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g8 (by decide) p11447 rfl p11443 rfl
          · rcases Nat.lt_or_ge n 11454 with r6 | l6
            · rcases Nat.lt_or_ge n 11453 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g729 (by decide) p11443 rfl p10723 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g100 (by decide) p11437 rfl p11353 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g125 g361 (by decide) p11329 rfl p11093 rfl
  · rcases Nat.lt_or_ge n 11480 with r2 | l2
    · rcases Nat.lt_or_ge n 11468 with r3 | l3
      · rcases Nat.lt_or_ge n 11462 with r4 | l4
        · rcases Nat.lt_or_ge n 11459 with r5 | l5
          · rcases Nat.lt_or_ge n 11457 with r6 | l6
            · rcases Nat.lt_or_ge n 11456 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g8 g32 (by decide) p11447 rfl p11423 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g169 (by decide) p11447 rfl p11287 rfl
            · rcases Nat.lt_or_ge n 11458 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g64 g128 (by decide) p11393 rfl p11329 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g729 g1089 (by decide) p10729 rfl p10369 rfl
          · rcases Nat.lt_or_ge n 11461 with r6 | l6
            · rcases Nat.lt_or_ge n 11460 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g36 (by decide) p11443 rfl p11423 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g289 (by decide) p11411 rfl p11171 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g108 g144 (by decide) p11353 rfl p11317 rfl
        · rcases Nat.lt_or_ge n 11465 with r5 | l5
          · rcases Nat.lt_or_ge n 11464 with r6 | l6
            · rcases Nat.lt_or_ge n 11463 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g289 (by decide) p11437 rfl p11173 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g64 (by decide) p11447 rfl p11399 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g81 (by decide) p11437 rfl p11383 rfl
          · rcases Nat.lt_or_ge n 11467 with r6 | l6
            · rcases Nat.lt_or_ge n 11466 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g72 g144 (by decide) p11393 rfl p11321 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g289 g529 (by decide) p11177 rfl p10937 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g216 g576 (by decide) p11251 rfl p10891 rfl
      · rcases Nat.lt_or_ge n 11474 with r4 | l4
        · rcases Nat.lt_or_ge n 11471 with r5 | l5
          · rcases Nat.lt_or_ge n 11470 with r6 | l6
            · rcases Nat.lt_or_ge n 11469 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g1 g25 (by decide) p11467 rfl p11443 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g100 (by decide) p11437 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g1331 (by decide) p11443 rfl p10139 rfl
          · rcases Nat.lt_or_ge n 11473 with r6 | l6
            · rcases Nat.lt_or_ge n 11472 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g72 (by decide) p11467 rfl p11399 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p11471 rfl p11447 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g36 g144 (by decide) p11437 rfl p11329 rfl
        · rcases Nat.lt_or_ge n 11477 with r5 | l5
          · rcases Nat.lt_or_ge n 11476 with r6 | l6
            · rcases Nat.lt_or_ge n 11475 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g27 g81 (by decide) p11447 rfl p11393 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g8 (by decide) p11471 rfl p11467 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g125 (by decide) p11467 rfl p11351 rfl
          · rcases Nat.lt_or_ge n 11479 with r6 | l6
            · rcases Nat.lt_or_ge n 11478 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g108 g216 (by decide) p11369 rfl p11261 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g361 (by decide) p11353 rfl p11117 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g8 g32 (by decide) p11471 rfl p11447 rfl
    · rcases Nat.lt_or_ge n 11493 with r3 | l3
      · rcases Nat.lt_or_ge n 11487 with r4 | l4
        · rcases Nat.lt_or_ge n 11484 with r5 | l5
          · rcases Nat.lt_or_ge n 11482 with r6 | l6
            · rcases Nat.lt_or_ge n 11481 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g9 g81 (by decide) p11471 rfl p11399 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g128 g968 (by decide) p11353 rfl p10513 rfl
            · rcases Nat.lt_or_ge n 11483 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g225 g243 (by decide) p11257 rfl p11239 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g16 g36 (by decide) p11467 rfl p11447 rfl
          · rcases Nat.lt_or_ge n 11486 with r6 | l6
            · rcases Nat.lt_or_ge n 11485 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g625 (by decide) p11483 rfl p10859 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g288 g324 (by decide) p11197 rfl p11161 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g49 g169 (by decide) p11437 rfl p11317 rfl
        · rcases Nat.lt_or_ge n 11490 with r5 | l5
          · rcases Nat.lt_or_ge n 11489 with r6 | l6
            · rcases Nat.lt_or_ge n 11488 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g4 g16 (by decide) p11483 rfl p11471 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g441 g1089 (by decide) p11047 rfl p10399 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g216 g432 (by decide) p11273 rfl p11057 rfl
          · rcases Nat.lt_or_ge n 11492 with r6 | l6
            · rcases Nat.lt_or_ge n 11491 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g121 (by decide) p11489 rfl p11369 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g108 (by decide) p11483 rfl p11383 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g1 g9 (by decide) p11491 rfl p11483 rfl
      · rcases Nat.lt_or_ge n 11499 with r4 | l4
        · rcases Nat.lt_or_ge n 11496 with r5 | l5
          · rcases Nat.lt_or_ge n 11495 with r6 | l6
            · rcases Nat.lt_or_ge n 11494 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g100 (by decide) p11489 rfl p11393 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g125 (by decide) p11467 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g72 (by decide) p11491 rfl p11423 rfl
          · rcases Nat.lt_or_ge n 11498 with r6 | l6
            · rcases Nat.lt_or_ge n 11497 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g49 (by decide) p11471 rfl p11447 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g128 (by decide) p11489 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g9 (by decide) p11497 rfl p11489 rfl
        · rcases Nat.lt_or_ge n 11502 with r5 | l5
          · rcases Nat.lt_or_ge n 11501 with r6 | l6
            · rcases Nat.lt_or_ge n 11500 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g16 (by decide) p11491 rfl p11483 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g243 (by decide) p11491 rfl p11257 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g64 (by decide) p11497 rfl p11437 rfl
          · rcases Nat.lt_or_ge n 11504 with r6 | l6
            · rcases Nat.lt_or_ge n 11503 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g289 g343 (by decide) p11213 rfl p11159 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g36 (by decide) p11471 rfl p11467 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g1 g81 (by decide) p11503 rfl p11423 rfl

private lemma c11 (n : ℕ) (hge : 10405 ≤ n) (l0 : 11505 ≤ n) (r0 : n < 11605) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 11555 with r1 | l1
  · rcases Nat.lt_or_ge n 11530 with r2 | l2
    · rcases Nat.lt_or_ge n 11518 with r3 | l3
      · rcases Nat.lt_or_ge n 11512 with r4 | l4
        · rcases Nat.lt_or_ge n 11509 with r5 | l5
          · rcases Nat.lt_or_ge n 11507 with r6 | l6
            · rcases Nat.lt_or_ge n 11506 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g8 g16 (by decide) p11497 rfl p11489 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g675 (by decide) p11497 rfl p10831 rfl
            · rcases Nat.lt_or_ge n 11508 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g4 g16 (by decide) p11503 rfl p11491 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g25 g125 (by decide) p11483 rfl p11383 rfl
          · rcases Nat.lt_or_ge n 11511 with r6 | l6
            · rcases Nat.lt_or_ge n 11510 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g72 g392 (by decide) p11437 rfl p11117 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g361 (by decide) p11483 rfl p11149 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g8 g64 (by decide) p11503 rfl p11447 rfl
        · rcases Nat.lt_or_ge n 11515 with r5 | l5
          · rcases Nat.lt_or_ge n 11514 with r6 | l6
            · rcases Nat.lt_or_ge n 11513 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g9 g225 (by decide) p11503 rfl p11287 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g144 (by decide) p11497 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g121 (by decide) p11489 rfl p11393 rfl
          · rcases Nat.lt_or_ge n 11517 with r6 | l6
            · rcases Nat.lt_or_ge n 11516 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g72 (by decide) p11483 rfl p11443 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g27 (by decide) p11491 rfl p11489 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g196 g200 (by decide) p11321 rfl p11317 rfl
      · rcases Nat.lt_or_ge n 11524 with r4 | l4
        · rcases Nat.lt_or_ge n 11521 with r5 | l5
          · rcases Nat.lt_or_ge n 11520 with r6 | l6
            · rcases Nat.lt_or_ge n 11519 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g27 g81 (by decide) p11491 rfl p11437 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g36 (by decide) p11503 rfl p11483 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g49 (by decide) p11519 rfl p11471 rfl
          · rcases Nat.lt_or_ge n 11523 with r6 | l6
            · rcases Nat.lt_or_ge n 11522 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g128 (by decide) p11489 rfl p11393 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g169 (by decide) p11497 rfl p11353 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g32 (by decide) p11519 rfl p11491 rfl
        · rcases Nat.lt_or_ge n 11527 with r5 | l5
          · rcases Nat.lt_or_ge n 11526 with r6 | l6
            · rcases Nat.lt_or_ge n 11525 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g27 g81 (by decide) p11497 rfl p11443 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g196 (by decide) p11489 rfl p11329 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1225 g1849 (by decide) p10301 rfl p9677 rfl
          · rcases Nat.lt_or_ge n 11529 with r6 | l6
            · rcases Nat.lt_or_ge n 11528 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g36 (by decide) p11519 rfl p11491 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g9 (by decide) p11527 rfl p11519 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g32 g200 (by decide) p11497 rfl p11329 rfl
    · rcases Nat.lt_or_ge n 11543 with r3 | l3
      · rcases Nat.lt_or_ge n 11537 with r4 | l4
        · rcases Nat.lt_or_ge n 11534 with r5 | l5
          · rcases Nat.lt_or_ge n 11532 with r6 | l6
            · rcases Nat.lt_or_ge n 11531 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g27 g243 (by decide) p11503 rfl p11287 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g64 (by decide) p11527 rfl p11467 rfl
            · rcases Nat.lt_or_ge n 11533 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g49 g121 (by decide) p11483 rfl p11411 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g36 g216 (by decide) p11497 rfl p11317 rfl
          · rcases Nat.lt_or_ge n 11536 with r6 | l6
            · rcases Nat.lt_or_ge n 11535 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g361 g441 (by decide) p11173 rfl p11093 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g16 (by decide) p11527 rfl p11519 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g125 (by decide) p11527 rfl p11411 rfl
        · rcases Nat.lt_or_ge n 11540 with r5 | l5
          · rcases Nat.lt_or_ge n 11539 with r6 | l6
            · rcases Nat.lt_or_ge n 11538 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g100 g144 (by decide) p11437 rfl p11393 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g169 (by decide) p11489 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g36 g72 (by decide) p11503 rfl p11467 rfl
          · rcases Nat.lt_or_ge n 11542 with r6 | l6
            · rcases Nat.lt_or_ge n 11541 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g49 g289 (by decide) p11491 rfl p11251 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g392 g484 (by decide) p11149 rfl p11057 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g225 g243 (by decide) p11317 rfl p11299 rfl
      · rcases Nat.lt_or_ge n 11549 with r4 | l4
        · rcases Nat.lt_or_ge n 11546 with r5 | l5
          · rcases Nat.lt_or_ge n 11545 with r6 | l6
            · rcases Nat.lt_or_ge n 11544 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g16 g72 (by decide) p11527 rfl p11471 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g121 (by decide) p11519 rfl p11423 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g108 g216 (by decide) p11437 rfl p11329 rfl
          · rcases Nat.lt_or_ge n 11548 with r6 | l6
            · rcases Nat.lt_or_ge n 11547 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g49 (by decide) p11519 rfl p11497 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g100 (by decide) p11483 rfl p11447 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g81 g125 (by decide) p11467 rfl p11423 rfl
        · rcases Nat.lt_or_ge n 11552 with r5 | l5
          · rcases Nat.lt_or_ge n 11551 with r6 | l6
            · rcases Nat.lt_or_ge n 11550 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g196 g288 (by decide) p11353 rfl p11261 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g289 (by decide) p11549 rfl p11261 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g32 g108 (by decide) p11519 rfl p11443 rfl
          · rcases Nat.lt_or_ge n 11554 with r6 | l6
            · rcases Nat.lt_or_ge n 11553 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g25 (by decide) p11551 rfl p11527 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g64 (by decide) p11549 rfl p11489 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g27 g225 (by decide) p11527 rfl p11329 rfl
  · rcases Nat.lt_or_ge n 11580 with r2 | l2
    · rcases Nat.lt_or_ge n 11568 with r3 | l3
      · rcases Nat.lt_or_ge n 11562 with r4 | l4
        · rcases Nat.lt_or_ge n 11559 with r5 | l5
          · rcases Nat.lt_or_ge n 11557 with r6 | l6
            · rcases Nat.lt_or_ge n 11556 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g4 g36 (by decide) p11551 rfl p11519 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g343 g529 (by decide) p11213 rfl p11027 rfl
            · rcases Nat.lt_or_ge n 11558 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g8 g500 (by decide) p11549 rfl p11057 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g9 g121 (by decide) p11549 rfl p11437 rfl
          · rcases Nat.lt_or_ge n 11561 with r6 | l6
            · rcases Nat.lt_or_ge n 11560 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g32 (by decide) p11551 rfl p11527 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g243 (by decide) p11551 rfl p11317 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g64 g72 (by decide) p11497 rfl p11489 rfl
        · rcases Nat.lt_or_ge n 11565 with r5 | l5
          · rcases Nat.lt_or_ge n 11564 with r6 | l6
            · rcases Nat.lt_or_ge n 11563 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g125 g169 (by decide) p11437 rfl p11393 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g72 (by decide) p11527 rfl p11491 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g81 g121 (by decide) p11483 rfl p11443 rfl
          · rcases Nat.lt_or_ge n 11567 with r6 | l6
            · rcases Nat.lt_or_ge n 11566 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g128 (by decide) p11549 rfl p11437 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g675 g729 (by decide) p10891 rfl p10837 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g16 g64 (by decide) p11551 rfl p11503 rfl
      · rcases Nat.lt_or_ge n 11574 with r4 | l4
        · rcases Nat.lt_or_ge n 11571 with r5 | l5
          · rcases Nat.lt_or_ge n 11570 with r6 | l6
            · rcases Nat.lt_or_ge n 11569 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g49 g121 (by decide) p11519 rfl p11447 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g200 (by decide) p11497 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g81 g841 (by decide) p11489 rfl p10729 rfl
          · rcases Nat.lt_or_ge n 11573 with r6 | l6
            · rcases Nat.lt_or_ge n 11572 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g100 g128 (by decide) p11471 rfl p11443 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g81 g125 (by decide) p11491 rfl p11447 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g256 g400 (by decide) p11317 rfl p11173 rfl
        · rcases Nat.lt_or_ge n 11577 with r5 | l5
          · rcases Nat.lt_or_ge n 11576 with r6 | l6
            · rcases Nat.lt_or_ge n 11575 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g361 (by decide) p11549 rfl p11213 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g108 (by decide) p11503 rfl p11467 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g27 (by decide) p11551 rfl p11549 rfl
          · rcases Nat.lt_or_ge n 11579 with r6 | l6
            · rcases Nat.lt_or_ge n 11578 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g256 g400 (by decide) p11321 rfl p11177 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p11551 rfl p11497 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g108 g196 (by decide) p11471 rfl p11383 rfl
    · rcases Nat.lt_or_ge n 11593 with r3 | l3
      · rcases Nat.lt_or_ge n 11587 with r4 | l4
        · rcases Nat.lt_or_ge n 11584 with r5 | l5
          · rcases Nat.lt_or_ge n 11582 with r6 | l6
            · rcases Nat.lt_or_ge n 11581 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g1 g169 (by decide) p11579 rfl p11411 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g144 (by decide) p11549 rfl p11437 rfl
            · rcases Nat.lt_or_ge n 11583 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g343 g625 (by decide) p11239 rfl p10957 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g4 g32 (by decide) p11579 rfl p11551 rfl
          · rcases Nat.lt_or_ge n 11586 with r6 | l6
            · rcases Nat.lt_or_ge n 11585 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g675 (by decide) p11503 rfl p10909 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g216 (by decide) p11549 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g343 g529 (by decide) p11243 rfl p11057 rfl
        · rcases Nat.lt_or_ge n 11590 with r5 | l5
          · rcases Nat.lt_or_ge n 11589 with r6 | l6
            · rcases Nat.lt_or_ge n 11588 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g36 (by decide) p11579 rfl p11551 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g9 (by decide) p11587 rfl p11579 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g100 g196 (by decide) p11489 rfl p11393 rfl
          · rcases Nat.lt_or_ge n 11592 with r6 | l6
            · rcases Nat.lt_or_ge n 11591 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g441 g729 (by decide) p11149 rfl p10861 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g64 (by decide) p11587 rfl p11527 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g121 g125 (by decide) p11471 rfl p11467 rfl
      · rcases Nat.lt_or_ge n 11599 with r4 | l4
        · rcases Nat.lt_or_ge n 11596 with r5 | l5
          · rcases Nat.lt_or_ge n 11595 with r6 | l6
            · rcases Nat.lt_or_ge n 11594 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g200 g432 (by decide) p11393 rfl p11161 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g225 (by decide) p11593 rfl p11369 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g16 (by decide) p11587 rfl p11579 rfl
          · rcases Nat.lt_or_ge n 11598 with r6 | l6
            · rcases Nat.lt_or_ge n 11597 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g125 (by decide) p11587 rfl p11471 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g100 (by decide) p11593 rfl p11497 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g49 (by decide) p11597 rfl p11549 rfl
        · rcases Nat.lt_or_ge n 11602 with r5 | l5
          · rcases Nat.lt_or_ge n 11601 with r6 | l6
            · rcases Nat.lt_or_ge n 11600 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g72 g108 (by decide) p11527 rfl p11491 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g81 (by decide) p11551 rfl p11519 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g8 (by decide) p11597 rfl p11593 rfl
          · rcases Nat.lt_or_ge n 11604 with r6 | l6
            · rcases Nat.lt_or_ge n 11603 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g441 (by decide) p11593 rfl p11161 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g100 (by decide) p11587 rfl p11503 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g25 g121 (by decide) p11579 rfl p11483 rfl

private lemma c12 (n : ℕ) (hge : 10405 ≤ n) (l0 : 11605 ≤ n) (r0 : n < 11705) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 11655 with r1 | l1
  · rcases Nat.lt_or_ge n 11630 with r2 | l2
    · rcases Nat.lt_or_ge n 11618 with r3 | l3
      · rcases Nat.lt_or_ge n 11612 with r4 | l4
        · rcases Nat.lt_or_ge n 11609 with r5 | l5
          · rcases Nat.lt_or_ge n 11607 with r6 | l6
            · rcases Nat.lt_or_ge n 11606 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g8 g108 (by decide) p11597 rfl p11497 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p11597 rfl p11579 rfl
            · rcases Nat.lt_or_ge n 11608 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g196 g256 (by decide) p11411 rfl p11351 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g81 g125 (by decide) p11527 rfl p11483 rfl
          · rcases Nat.lt_or_ge n 11611 with r6 | l6
            · rcases Nat.lt_or_ge n 11610 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g216 (by decide) p11593 rfl p11393 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g289 (by decide) p11489 rfl p11321 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g32 g108 (by decide) p11579 rfl p11503 rfl
        · rcases Nat.lt_or_ge n 11615 with r5 | l5
          · rcases Nat.lt_or_ge n 11614 with r6 | l6
            · rcases Nat.lt_or_ge n 11613 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g121 (by decide) p11587 rfl p11491 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g64 (by decide) p11597 rfl p11549 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g125 (by decide) p11587 rfl p11489 rfl
          · rcases Nat.lt_or_ge n 11617 with r6 | l6
            · rcases Nat.lt_or_ge n 11616 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g36 g64 (by decide) p11579 rfl p11551 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g169 (by decide) p11491 rfl p11447 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g128 g288 (by decide) p11489 rfl p11329 rfl
      · rcases Nat.lt_or_ge n 11624 with r4 | l4
        · rcases Nat.lt_or_ge n 11621 with r5 | l5
          · rcases Nat.lt_or_ge n 11620 with r6 | l6
            · rcases Nat.lt_or_ge n 11619 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g1 g25 (by decide) p11617 rfl p11593 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g100 (by decide) p11587 rfl p11519 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g729 (by decide) p11593 rfl p10891 rfl
          · rcases Nat.lt_or_ge n 11623 with r6 | l6
            · rcases Nat.lt_or_ge n 11622 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g72 (by decide) p11617 rfl p11549 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p11621 rfl p11597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g36 g72 (by decide) p11587 rfl p11551 rfl
        · rcases Nat.lt_or_ge n 11627 with r5 | l5
          · rcases Nat.lt_or_ge n 11626 with r6 | l6
            · rcases Nat.lt_or_ge n 11625 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g27 g121 (by decide) p11597 rfl p11503 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g8 (by decide) p11621 rfl p11617 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g243 (by decide) p11617 rfl p11383 rfl
          · rcases Nat.lt_or_ge n 11629 with r6 | l6
            · rcases Nat.lt_or_ge n 11628 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g100 g108 (by decide) p11527 rfl p11519 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g125 (by decide) p11579 rfl p11503 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g8 g32 (by decide) p11621 rfl p11597 rfl
    · rcases Nat.lt_or_ge n 11643 with r3 | l3
      · rcases Nat.lt_or_ge n 11637 with r4 | l4
        · rcases Nat.lt_or_ge n 11634 with r5 | l5
          · rcases Nat.lt_or_ge n 11632 with r6 | l6
            · rcases Nat.lt_or_ge n 11631 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g9 g81 (by decide) p11621 rfl p11549 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g128 g392 (by decide) p11503 rfl p11239 rfl
            · rcases Nat.lt_or_ge n 11633 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g81 g675 (by decide) p11551 rfl p10957 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g16 g36 (by decide) p11617 rfl p11597 rfl
          · rcases Nat.lt_or_ge n 11636 with r6 | l6
            · rcases Nat.lt_or_ge n 11635 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g361 (by decide) p11633 rfl p11273 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g108 g144 (by decide) p11527 rfl p11491 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g49 g169 (by decide) p11587 rfl p11467 rfl
        · rcases Nat.lt_or_ge n 11640 with r5 | l5
          · rcases Nat.lt_or_ge n 11639 with r6 | l6
            · rcases Nat.lt_or_ge n 11638 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g4 g16 (by decide) p11633 rfl p11621 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g441 g729 (by decide) p11197 rfl p10909 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g196 g216 (by decide) p11443 rfl p11423 rfl
          · rcases Nat.lt_or_ge n 11642 with r6 | l6
            · rcases Nat.lt_or_ge n 11641 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g121 g169 (by decide) p11519 rfl p11471 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g144 (by decide) p11633 rfl p11497 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g9 g25 (by decide) p11633 rfl p11617 rfl
      · rcases Nat.lt_or_ge n 11649 with r4 | l4
        · rcases Nat.lt_or_ge n 11646 with r5 | l5
          · rcases Nat.lt_or_ge n 11645 with r6 | l6
            · rcases Nat.lt_or_ge n 11644 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g64 g196 (by decide) p11579 rfl p11447 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g125 (by decide) p11617 rfl p11519 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g324 g432 (by decide) p11321 rfl p11213 rfl
          · rcases Nat.lt_or_ge n 11648 with r6 | l6
            · rcases Nat.lt_or_ge n 11647 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g49 (by decide) p11621 rfl p11597 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g128 g144 (by decide) p11519 rfl p11503 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g27 g121 (by decide) p11621 rfl p11527 rfl
        · rcases Nat.lt_or_ge n 11652 with r5 | l5
          · rcases Nat.lt_or_ge n 11651 with r6 | l6
            · rcases Nat.lt_or_ge n 11650 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g16 g32 (by decide) p11633 rfl p11617 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g2187 g2601 (by decide) p9463 rfl p9049 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g64 g72 (by decide) p11587 rfl p11579 rfl
          · rcases Nat.lt_or_ge n 11654 with r6 | l6
            · rcases Nat.lt_or_ge n 11653 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g125 g169 (by decide) p11527 rfl p11483 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g36 (by decide) p11621 rfl p11617 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g243 g343 (by decide) p11411 rfl p11311 rfl
  · rcases Nat.lt_or_ge n 11680 with r2 | l2
    · rcases Nat.lt_or_ge n 11668 with r3 | l3
      · rcases Nat.lt_or_ge n 11662 with r4 | l4
        · rcases Nat.lt_or_ge n 11659 with r5 | l5
          · rcases Nat.lt_or_ge n 11657 with r6 | l6
            · rcases Nat.lt_or_ge n 11656 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g128 g256 (by decide) p11527 rfl p11399 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1089 g1125 (by decide) p10567 rfl p10531 rfl
            · rcases Nat.lt_or_ge n 11658 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g36 g64 (by decide) p11621 rfl p11593 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g1 g25 (by decide) p11657 rfl p11633 rfl
          · rcases Nat.lt_or_ge n 11661 with r6 | l6
            · rcases Nat.lt_or_ge n 11660 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g72 g108 (by decide) p11587 rfl p11551 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p11633 rfl p11579 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g64 (by decide) p11657 rfl p11597 rfl
        · rcases Nat.lt_or_ge n 11665 with r5 | l5
          · rcases Nat.lt_or_ge n 11664 with r6 | l6
            · rcases Nat.lt_or_ge n 11663 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g225 g675 (by decide) p11437 rfl p10987 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g144 g196 (by decide) p11519 rfl p11467 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g343 g1331 (by decide) p11321 rfl p10333 rfl
          · rcases Nat.lt_or_ge n 11667 with r6 | l6
            · rcases Nat.lt_or_ge n 11666 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g32 (by decide) p11657 rfl p11633 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g49 (by decide) p11657 rfl p11617 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g196 g200 (by decide) p11471 rfl p11467 rfl
      · rcases Nat.lt_or_ge n 11674 with r4 | l4
        · rcases Nat.lt_or_ge n 11671 with r5 | l5
          · rcases Nat.lt_or_ge n 11670 with r6 | l6
            · rcases Nat.lt_or_ge n 11669 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g81 g225 (by decide) p11587 rfl p11443 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g72 (by decide) p11633 rfl p11597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g49 g121 (by decide) p11621 rfl p11549 rfl
          · rcases Nat.lt_or_ge n 11673 with r6 | l6
            · rcases Nat.lt_or_ge n 11672 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g144 g200 (by decide) p11527 rfl p11471 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g169 (by decide) p11551 rfl p11503 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g16 g400 (by decide) p11657 rfl p11273 rfl
        · rcases Nat.lt_or_ge n 11677 with r5 | l5
          · rcases Nat.lt_or_ge n 11676 with r6 | l6
            · rcases Nat.lt_or_ge n 11675 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g81 g125 (by decide) p11593 rfl p11549 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g324 g432 (by decide) p11351 rfl p11243 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g125 g2197 (by decide) p11551 rfl p9479 rfl
          · rcases Nat.lt_or_ge n 11679 with r6 | l6
            · rcases Nat.lt_or_ge n 11678 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g128 g324 (by decide) p11549 rfl p11353 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g81 (by decide) p11677 rfl p11597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g100 g128 (by decide) p11579 rfl p11551 rfl
    · rcases Nat.lt_or_ge n 11693 with r3 | l3
      · rcases Nat.lt_or_ge n 11687 with r4 | l4
        · rcases Nat.lt_or_ge n 11684 with r5 | l5
          · rcases Nat.lt_or_ge n 11682 with r6 | l6
            · rcases Nat.lt_or_ge n 11681 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g243 g441 (by decide) p11437 rfl p11239 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g64 (by decide) p11677 rfl p11617 rfl
            · rcases Nat.lt_or_ge n 11683 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g1 g25 (by decide) p11681 rfl p11657 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g200 g216 (by decide) p11483 rfl p11467 rfl
          · rcases Nat.lt_or_ge n 11686 with r6 | l6
            · rcases Nat.lt_or_ge n 11685 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g441 (by decide) p11657 rfl p11243 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g8 (by decide) p11681 rfl p11677 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g243 (by decide) p11677 rfl p11443 rfl
        · rcases Nat.lt_or_ge n 11690 with r5 | l5
          · rcases Nat.lt_or_ge n 11689 with r6 | l6
            · rcases Nat.lt_or_ge n 11688 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g100 g108 (by decide) p11587 rfl p11579 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g169 g289 (by decide) p11519 rfl p11399 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g32 (by decide) p11681 rfl p11657 rfl
          · rcases Nat.lt_or_ge n 11692 with r6 | l6
            · rcases Nat.lt_or_ge n 11691 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g9 (by decide) p11689 rfl p11681 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g200 g392 (by decide) p11491 rfl p11299 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g225 g441 (by decide) p11467 rfl p11251 rfl
      · rcases Nat.lt_or_ge n 11699 with r4 | l4
        · rcases Nat.lt_or_ge n 11696 with r5 | l5
          · rcases Nat.lt_or_ge n 11695 with r6 | l6
            · rcases Nat.lt_or_ge n 11694 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g16 (by decide) p11689 rfl p11677 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g343 g625 (by decide) p11351 rfl p11069 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g108 g144 (by decide) p11587 rfl p11551 rfl
          · rcases Nat.lt_or_ge n 11698 with r6 | l6
            · rcases Nat.lt_or_ge n 11697 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g169 g225 (by decide) p11527 rfl p11471 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g16 (by decide) p11689 rfl p11681 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g81 (by decide) p11689 rfl p11617 rfl
        · rcases Nat.lt_or_ge n 11702 with r5 | l5
          · rcases Nat.lt_or_ge n 11701 with r6 | l6
            · rcases Nat.lt_or_ge n 11700 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g196 g216 (by decide) p11503 rfl p11483 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g121 (by decide) p11699 rfl p11579 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g108 g864 (by decide) p11593 rfl p10837 rfl
          · rcases Nat.lt_or_ge n 11704 with r6 | l6
            · rcases Nat.lt_or_ge n 11703 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g25 (by decide) p11701 rfl p11677 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g200 (by decide) p11699 rfl p11503 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g27 g125 (by decide) p11677 rfl p11579 rfl

private lemma c13 (n : ℕ) (hge : 10405 ≤ n) (l0 : 11705 ≤ n) (r0 : n < 11805) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 11755 with r1 | l1
  · rcases Nat.lt_or_ge n 11730 with r2 | l2
    · rcases Nat.lt_or_ge n 11718 with r3 | l3
      · rcases Nat.lt_or_ge n 11712 with r4 | l4
        · rcases Nat.lt_or_ge n 11709 with r5 | l5
          · rcases Nat.lt_or_ge n 11707 with r6 | l6
            · rcases Nat.lt_or_ge n 11706 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g4 g16 (by decide) p11701 rfl p11689 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g49 (by decide) p11681 rfl p11657 rfl
            · rcases Nat.lt_or_ge n 11708 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g8 g128 (by decide) p11699 rfl p11579 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g9 g27 (by decide) p11699 rfl p11681 rfl
          · rcases Nat.lt_or_ge n 11711 with r6 | l6
            · rcases Nat.lt_or_ge n 11710 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g32 (by decide) p11701 rfl p11677 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g243 (by decide) p11701 rfl p11467 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g288 g400 (by decide) p11423 rfl p11311 rfl
        · rcases Nat.lt_or_ge n 11715 with r5 | l5
          · rcases Nat.lt_or_ge n 11714 with r6 | l6
            · rcases Nat.lt_or_ge n 11713 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g125 g289 (by decide) p11587 rfl p11423 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g36 (by decide) p11681 rfl p11677 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g81 (by decide) p11689 rfl p11633 rfl
          · rcases Nat.lt_or_ge n 11717 with r6 | l6
            · rcases Nat.lt_or_ge n 11716 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g128 (by decide) p11699 rfl p11587 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g225 (by decide) p11689 rfl p11491 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g16 g36 (by decide) p11701 rfl p11681 rfl
      · rcases Nat.lt_or_ge n 11724 with r4 | l4
        · rcases Nat.lt_or_ge n 11721 with r5 | l5
          · rcases Nat.lt_or_ge n 11720 with r6 | l6
            · rcases Nat.lt_or_ge n 11719 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g1 g121 (by decide) p11717 rfl p11597 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g200 g216 (by decide) p11519 rfl p11503 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g169 (by decide) p11719 rfl p11551 rfl
          · rcases Nat.lt_or_ge n 11723 with r6 | l6
            · rcases Nat.lt_or_ge n 11722 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g32 (by decide) p11717 rfl p11689 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g225 (by decide) p11597 rfl p11497 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g144 (by decide) p11719 rfl p11579 rfl
        · rcases Nat.lt_or_ge n 11727 with r5 | l5
          · rcases Nat.lt_or_ge n 11726 with r6 | l6
            · rcases Nat.lt_or_ge n 11725 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g25 g841 (by decide) p11699 rfl p10883 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g36 (by decide) p11717 rfl p11689 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g25 (by decide) p11717 rfl p11701 rfl
          · rcases Nat.lt_or_ge n 11729 with r6 | l6
            · rcases Nat.lt_or_ge n 11728 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g200 (by decide) p11719 rfl p11527 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p11719 rfl p11701 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g72 g108 (by decide) p11657 rfl p11621 rfl
    · rcases Nat.lt_or_ge n 11743 with r3 | l3
      · rcases Nat.lt_or_ge n 11737 with r4 | l4
        · rcases Nat.lt_or_ge n 11734 with r5 | l5
          · rcases Nat.lt_or_ge n 11732 with r6 | l6
            · rcases Nat.lt_or_ge n 11731 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g49 g361 (by decide) p11681 rfl p11369 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g144 (by decide) p11699 rfl p11587 rfl
            · rcases Nat.lt_or_ge n 11733 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g1 g243 (by decide) p11731 rfl p11489 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g16 g32 (by decide) p11717 rfl p11701 rfl
          · rcases Nat.lt_or_ge n 11736 with r6 | l6
            · rcases Nat.lt_or_ge n 11735 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g243 g675 (by decide) p11491 rfl p11059 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p11731 rfl p11719 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g289 g343 (by decide) p11447 rfl p11393 rfl
        · rcases Nat.lt_or_ge n 11740 with r5 | l5
          · rcases Nat.lt_or_ge n 11739 with r6 | l6
            · rcases Nat.lt_or_ge n 11738 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g36 g144 (by decide) p11701 rfl p11593 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g81 (by decide) p11689 rfl p11657 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g256 (by decide) p11731 rfl p11483 rfl
          · rcases Nat.lt_or_ge n 11742 with r6 | l6
            · rcases Nat.lt_or_ge n 11741 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g243 (by decide) p11731 rfl p11497 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g108 (by decide) p11677 rfl p11633 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g25 g121 (by decide) p11717 rfl p11621 rfl
      · rcases Nat.lt_or_ge n 11749 with r4 | l4
        · rcases Nat.lt_or_ge n 11746 with r5 | l5
          · rcases Nat.lt_or_ge n 11745 with r6 | l6
            · rcases Nat.lt_or_ge n 11744 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g216 g392 (by decide) p11527 rfl p11351 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p11743 rfl p11719 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g64 g128 (by decide) p11681 rfl p11617 rfl
          · rcases Nat.lt_or_ge n 11748 with r6 | l6
            · rcases Nat.lt_or_ge n 11747 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g125 (by decide) p11719 rfl p11621 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p11743 rfl p11731 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g49 g169 (by decide) p11699 rfl p11579 rfl
        · rcases Nat.lt_or_ge n 11752 with r5 | l5
          · rcases Nat.lt_or_ge n 11751 with r6 | l6
            · rcases Nat.lt_or_ge n 11750 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g32 g72 (by decide) p11717 rfl p11677 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g841 (by decide) p11701 rfl p10909 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g32 (by decide) p11743 rfl p11719 rfl
          · rcases Nat.lt_or_ge n 11754 with r6 | l6
            · rcases Nat.lt_or_ge n 11753 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g225 (by decide) p11743 rfl p11527 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g64 (by decide) p11717 rfl p11689 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g121 g343 (by decide) p11633 rfl p11411 rfl
  · rcases Nat.lt_or_ge n 11780 with r2 | l2
    · rcases Nat.lt_or_ge n 11768 with r3 | l3
      · rcases Nat.lt_or_ge n 11762 with r4 | l4
        · rcases Nat.lt_or_ge n 11759 with r5 | l5
          · rcases Nat.lt_or_ge n 11757 with r6 | l6
            · rcases Nat.lt_or_ge n 11756 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g36 g288 (by decide) p11719 rfl p11467 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g169 (by decide) p11731 rfl p11587 rfl
            · rcases Nat.lt_or_ge n 11758 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g100 g484 (by decide) p11657 rfl p11273 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g27 g81 (by decide) p11731 rfl p11677 rfl
          · rcases Nat.lt_or_ge n 11761 with r6 | l6
            · rcases Nat.lt_or_ge n 11760 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g16 g256 (by decide) p11743 rfl p11503 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g289 g361 (by decide) p11471 rfl p11399 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g72 g128 (by decide) p11689 rfl p11633 rfl
        · rcases Nat.lt_or_ge n 11765 with r5 | l5
          · rcases Nat.lt_or_ge n 11764 with r6 | l6
            · rcases Nat.lt_or_ge n 11763 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g81 g169 (by decide) p11681 rfl p11593 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g64 (by decide) p11731 rfl p11699 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1125 g1331 (by decide) p10639 rfl p10433 rfl
          · rcases Nat.lt_or_ge n 11767 with r6 | l6
            · rcases Nat.lt_or_ge n 11766 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g64 g108 (by decide) p11701 rfl p11657 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g169 (by decide) p11717 rfl p11597 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g36 g216 (by decide) p11731 rfl p11551 rfl
      · rcases Nat.lt_or_ge n 11774 with r4 | l4
        · rcases Nat.lt_or_ge n 11771 with r5 | l5
          · rcases Nat.lt_or_ge n 11770 with r6 | l6
            · rcases Nat.lt_or_ge n 11769 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g25 g49 (by decide) p11743 rfl p11719 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g400 g512 (by decide) p11369 rfl p11257 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g27 g81 (by decide) p11743 rfl p11689 rfl
          · rcases Nat.lt_or_ge n 11773 with r6 | l6
            · rcases Nat.lt_or_ge n 11772 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g72 g288 (by decide) p11699 rfl p11483 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g289 g361 (by decide) p11483 rfl p11411 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g72 g500 (by decide) p11701 rfl p11273 rfl
        · rcases Nat.lt_or_ge n 11777 with r5 | l5
          · rcases Nat.lt_or_ge n 11776 with r6 | l6
            · rcases Nat.lt_or_ge n 11775 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g225 g625 (by decide) p11549 rfl p11149 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g196 (by decide) p11743 rfl p11579 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g225 g729 (by decide) p11551 rfl p11047 rfl
          · rcases Nat.lt_or_ge n 11779 with r6 | l6
            · rcases Nat.lt_or_ge n 11778 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g100 g144 (by decide) p11677 rfl p11633 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g121 (by decide) p11777 rfl p11657 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g36 g200 (by decide) p11743 rfl p11579 rfl
    · rcases Nat.lt_or_ge n 11793 with r3 | l3
      · rcases Nat.lt_or_ge n 11787 with r4 | l4
        · rcases Nat.lt_or_ge n 11784 with r5 | l5
          · rcases Nat.lt_or_ge n 11782 with r6 | l6
            · rcases Nat.lt_or_ge n 11781 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g1 g49 (by decide) p11779 rfl p11731 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g64 (by decide) p11777 rfl p11717 rfl
            · rcases Nat.lt_or_ge n 11783 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g81 g125 (by decide) p11701 rfl p11657 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g4 g64 (by decide) p11779 rfl p11719 rfl
          · rcases Nat.lt_or_ge n 11786 with r6 | l6
            · rcases Nat.lt_or_ge n 11785 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g361 (by decide) p11783 rfl p11423 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g108 (by decide) p11777 rfl p11677 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g169 (by decide) p11777 rfl p11617 rfl
        · rcases Nat.lt_or_ge n 11790 with r5 | l5
          · rcases Nat.lt_or_ge n 11789 with r6 | l6
            · rcases Nat.lt_or_ge n 11788 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g4 g8 (by decide) p11783 rfl p11779 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g675 (by decide) p11779 rfl p11113 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g72 g100 (by decide) p11717 rfl p11689 rfl
          · rcases Nat.lt_or_ge n 11792 with r6 | l6
            · rcases Nat.lt_or_ge n 11791 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g169 (by decide) p11789 rfl p11621 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g72 (by decide) p11783 rfl p11719 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g9 g49 (by decide) p11783 rfl p11743 rfl
      · rcases Nat.lt_or_ge n 11799 with r4 | l4
        · rcases Nat.lt_or_ge n 11796 with r5 | l5
          · rcases Nat.lt_or_ge n 11795 with r6 | l6
            · rcases Nat.lt_or_ge n 11794 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g16 (by decide) p11789 rfl p11777 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g243 g441 (by decide) p11551 rfl p11353 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g64 (by decide) p11779 rfl p11731 rfl
          · rcases Nat.lt_or_ge n 11798 with r6 | l6
            · rcases Nat.lt_or_ge n 11797 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g625 g1369 (by decide) p11171 rfl p10427 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g108 (by decide) p11789 rfl p11689 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g81 (by decide) p11789 rfl p11717 rfl
        · rcases Nat.lt_or_ge n 11802 with r5 | l5
          · rcases Nat.lt_or_ge n 11801 with r6 | l6
            · rcases Nat.lt_or_ge n 11800 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g16 g100 (by decide) p11783 rfl p11699 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g81 g729 (by decide) p11719 rfl p11071 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g100 g144 (by decide) p11701 rfl p11657 rfl
          · rcases Nat.lt_or_ge n 11804 with r6 | l6
            · rcases Nat.lt_or_ge n 11803 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g25 (by decide) p11801 rfl p11777 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g216 (by decide) p11731 rfl p11587 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g25 g27 (by decide) p11779 rfl p11777 rfl

private lemma c14 (n : ℕ) (hge : 10405 ≤ n) (l0 : 11805 ≤ n) (r0 : n < 11905) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 11855 with r1 | l1
  · rcases Nat.lt_or_ge n 11830 with r2 | l2
    · rcases Nat.lt_or_ge n 11818 with r3 | l3
      · rcases Nat.lt_or_ge n 11812 with r4 | l4
        · rcases Nat.lt_or_ge n 11809 with r5 | l5
          · rcases Nat.lt_or_ge n 11807 with r6 | l6
            · rcases Nat.lt_or_ge n 11806 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g4 g16 (by decide) p11801 rfl p11789 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g125 (by decide) p11779 rfl p11681 rfl
            · rcases Nat.lt_or_ge n 11808 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g64 g108 (by decide) p11743 rfl p11699 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g1 g25 (by decide) p11807 rfl p11783 rfl
          · rcases Nat.lt_or_ge n 11811 with r6 | l6
            · rcases Nat.lt_or_ge n 11810 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g32 (by decide) p11801 rfl p11777 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p11801 rfl p11783 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g4 g32 (by decide) p11807 rfl p11779 rfl
        · rcases Nat.lt_or_ge n 11815 with r5 | l5
          · rcases Nat.lt_or_ge n 11814 with r6 | l6
            · rcases Nat.lt_or_ge n 11813 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g81 g225 (by decide) p11731 rfl p11587 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g196 (by decide) p11777 rfl p11617 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g25 (by decide) p11813 rfl p11789 rfl
          · rcases Nat.lt_or_ge n 11817 with r6 | l6
            · rcases Nat.lt_or_ge n 11816 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g32 (by decide) p11807 rfl p11783 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p11807 rfl p11789 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g4 g16 (by decide) p11813 rfl p11801 rfl
      · rcases Nat.lt_or_ge n 11824 with r4 | l4
        · rcases Nat.lt_or_ge n 11821 with r5 | l5
          · rcases Nat.lt_or_ge n 11820 with r6 | l6
            · rcases Nat.lt_or_ge n 11819 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g225 g1089 (by decide) p11593 rfl p10729 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g100 (by decide) p11783 rfl p11719 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g121 g841 (by decide) p11699 rfl p10979 rfl
          · rcases Nat.lt_or_ge n 11823 with r6 | l6
            · rcases Nat.lt_or_ge n 11822 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g8 g32 (by decide) p11813 rfl p11789 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g9 (by decide) p11821 rfl p11813 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g16 g400 (by decide) p11807 rfl p11423 rfl
        · rcases Nat.lt_or_ge n 11827 with r5 | l5
          · rcases Nat.lt_or_ge n 11826 with r6 | l6
            · rcases Nat.lt_or_ge n 11825 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g81 g125 (by decide) p11743 rfl p11699 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g36 (by decide) p11821 rfl p11789 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g25 g49 (by decide) p11801 rfl p11777 rfl
          · rcases Nat.lt_or_ge n 11829 with r6 | l6
            · rcases Nat.lt_or_ge n 11828 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g108 g128 (by decide) p11719 rfl p11699 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g27 (by decide) p11827 rfl p11801 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g8 g16 (by decide) p11821 rfl p11813 rfl
    · rcases Nat.lt_or_ge n 11843 with r3 | l3
      · rcases Nat.lt_or_ge n 11837 with r4 | l4
        · rcases Nat.lt_or_ge n 11834 with r5 | l5
          · rcases Nat.lt_or_ge n 11832 with r6 | l6
            · rcases Nat.lt_or_ge n 11831 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g9 g243 (by decide) p11821 rfl p11587 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g100 (by decide) p11827 rfl p11731 rfl
            · rcases Nat.lt_or_ge n 11833 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g1 g25 (by decide) p11831 rfl p11807 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g32 g144 (by decide) p11801 rfl p11689 rfl
          · rcases Nat.lt_or_ge n 11836 with r6 | l6
            · rcases Nat.lt_or_ge n 11835 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g27 (by decide) p11833 rfl p11807 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g8 (by decide) p11831 rfl p11827 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g243 (by decide) p11827 rfl p11593 rfl
        · rcases Nat.lt_or_ge n 11840 with r5 | l5
          · rcases Nat.lt_or_ge n 11839 with r6 | l6
            · rcases Nat.lt_or_ge n 11838 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g4 g16 (by decide) p11833 rfl p11821 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g49 (by decide) p11813 rfl p11789 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g32 (by decide) p11831 rfl p11807 rfl
          · rcases Nat.lt_or_ge n 11842 with r6 | l6
            · rcases Nat.lt_or_ge n 11841 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g1 g9 (by decide) p11839 rfl p11831 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g64 (by decide) p11833 rfl p11777 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g9 g125 (by decide) p11833 rfl p11717 rfl
      · rcases Nat.lt_or_ge n 11849 with r4 | l4
        · rcases Nat.lt_or_ge n 11846 with r5 | l5
          · rcases Nat.lt_or_ge n 11845 with r6 | l6
            · rcases Nat.lt_or_ge n 11844 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g4 g16 (by decide) p11839 rfl p11827 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g125 g361 (by decide) p11719 rfl p11483 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g32 g128 (by decide) p11813 rfl p11717 rfl
          · rcases Nat.lt_or_ge n 11848 with r6 | l6
            · rcases Nat.lt_or_ge n 11847 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g169 (by decide) p11821 rfl p11677 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g16 (by decide) p11839 rfl p11831 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g9 g27 (by decide) p11839 rfl p11821 rfl
        · rcases Nat.lt_or_ge n 11852 with r5 | l5
          · rcases Nat.lt_or_ge n 11851 with r6 | l6
            · rcases Nat.lt_or_ge n 11850 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g16 g36 (by decide) p11833 rfl p11813 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g49 g169 (by decide) p11801 rfl p11681 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g72 g108 (by decide) p11779 rfl p11743 rfl
          · rcases Nat.lt_or_ge n 11854 with r6 | l6
            · rcases Nat.lt_or_ge n 11853 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g25 g121 (by decide) p11827 rfl p11731 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g64 (by decide) p11821 rfl p11789 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g27 g1125 (by decide) p11827 rfl p10729 rfl
  · rcases Nat.lt_or_ge n 11880 with r2 | l2
    · rcases Nat.lt_or_ge n 11868 with r3 | l3
      · rcases Nat.lt_or_ge n 11862 with r4 | l4
        · rcases Nat.lt_or_ge n 11859 with r5 | l5
          · rcases Nat.lt_or_ge n 11857 with r6 | l6
            · rcases Nat.lt_or_ge n 11856 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g16 g72 (by decide) p11839 rfl p11783 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g49 (by decide) p11831 rfl p11807 rfl
            · rcases Nat.lt_or_ge n 11858 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g36 g200 (by decide) p11821 rfl p11657 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g25 g27 (by decide) p11833 rfl p11831 rfl
          · rcases Nat.lt_or_ge n 11861 with r6 | l6
            · rcases Nat.lt_or_ge n 11860 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g128 (by decide) p11827 rfl p11731 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p11833 rfl p11779 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g72 g144 (by decide) p11789 rfl p11717 rfl
        · rcases Nat.lt_or_ge n 11865 with r5 | l5
          · rcases Nat.lt_or_ge n 11864 with r6 | l6
            · rcases Nat.lt_or_ge n 11863 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g49 g343 (by decide) p11813 rfl p11519 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g32 g36 (by decide) p11831 rfl p11827 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g1 g25 (by decide) p11863 rfl p11839 rfl
          · rcases Nat.lt_or_ge n 11867 with r6 | l6
            · rcases Nat.lt_or_ge n 11866 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g32 g64 (by decide) p11833 rfl p11801 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g2187 (by decide) p11839 rfl p9679 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g4 g36 (by decide) p11863 rfl p11831 rfl
      · rcases Nat.lt_or_ge n 11874 with r4 | l4
        · rcases Nat.lt_or_ge n 11871 with r5 | l5
          · rcases Nat.lt_or_ge n 11870 with r6 | l6
            · rcases Nat.lt_or_ge n 11869 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g1 g125 (by decide) p11867 rfl p11743 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g432 (by decide) p11833 rfl p11437 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g49 g81 (by decide) p11821 rfl p11789 rfl
          · rcases Nat.lt_or_ge n 11873 with r6 | l6
            · rcases Nat.lt_or_ge n 11872 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g4 g8 (by decide) p11867 rfl p11863 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g675 (by decide) p11863 rfl p11197 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g72 g196 (by decide) p11801 rfl p11677 rfl
        · rcases Nat.lt_or_ge n 11877 with r5 | l5
          · rcases Nat.lt_or_ge n 11876 with r6 | l6
            · rcases Nat.lt_or_ge n 11875 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g1681 g2197 (by decide) p10193 rfl p9677 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g8 g36 (by decide) p11867 rfl p11839 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g9 g49 (by decide) p11867 rfl p11827 rfl
          · rcases Nat.lt_or_ge n 11879 with r6 | l6
            · rcases Nat.lt_or_ge n 11878 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g64 g100 (by decide) p11813 rfl p11777 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g441 g729 (by decide) p11437 rfl p11149 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g16 g72 (by decide) p11863 rfl p11807 rfl
    · rcases Nat.lt_or_ge n 11893 with r3 | l3
      · rcases Nat.lt_or_ge n 11887 with r4 | l4
        · rcases Nat.lt_or_ge n 11884 with r5 | l5
          · rcases Nat.lt_or_ge n 11882 with r6 | l6
            · rcases Nat.lt_or_ge n 11881 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g49 g361 (by decide) p11831 rfl p11519 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g200 g288 (by decide) p11681 rfl p11593 rfl
            · rcases Nat.lt_or_ge n 11883 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6) g49 g81 (by decide) p11833 rfl p11801 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7) g16 g100 (by decide) p11867 rfl p11783 rfl
          · rcases Nat.lt_or_ge n 11886 with r6 | l6
            · rcases Nat.lt_or_ge n 11885 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g441 g2025 (by decide) p11443 rfl p9859 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g72 (by decide) p11821 rfl p11813 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g169 g289 (by decide) p11717 rfl p11597 rfl
        · rcases Nat.lt_or_ge n 11890 with r5 | l5
          · rcases Nat.lt_or_ge n 11889 with r6 | l6
            · rcases Nat.lt_or_ge n 11888 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g108 g144 (by decide) p11779 rfl p11743 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g25 (by decide) p11887 rfl p11863 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g100 g200 (by decide) p11789 rfl p11689 rfl
          · rcases Nat.lt_or_ge n 11892 with r6 | l6
            · rcases Nat.lt_or_ge n 11891 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g729 (by decide) p11863 rfl p11161 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g64 (by decide) p11887 rfl p11827 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g25 g343 (by decide) p11867 rfl p11549 rfl
      · rcases Nat.lt_or_ge n 11899 with r4 | l4
        · rcases Nat.lt_or_ge n 11896 with r5 | l5
          · rcases Nat.lt_or_ge n 11895 with r6 | l6
            · rcases Nat.lt_or_ge n 11894 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g72 g216 (by decide) p11821 rfl p11677 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g81 (by decide) p11867 rfl p11813 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g32 (by decide) p11887 rfl p11863 rfl
          · rcases Nat.lt_or_ge n 11898 with r6 | l6
            · rcases Nat.lt_or_ge n 11897 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g1125 (by decide) p11887 rfl p10771 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g108 (by decide) p11833 rfl p11789 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g121 (by decide) p11897 rfl p11777 rfl
        · rcases Nat.lt_or_ge n 11902 with r5 | l5
          · rcases Nat.lt_or_ge n 11901 with r6 | l6
            · rcases Nat.lt_or_ge n 11900 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g32 g36 (by decide) p11867 rfl p11863 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g121 g169 (by decide) p11779 rfl p11731 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g100 (by decide) p11897 rfl p11801 rfl
          · rcases Nat.lt_or_ge n 11904 with r6 | l6
            · rcases Nat.lt_or_ge n 11903 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g125 (by decide) p11821 rfl p11777 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g36 (by decide) p11887 rfl p11867 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g1 g121 (by decide) p11903 rfl p11783 rfl

private lemma c15 (n : ℕ) (hge : 10405 ≤ n) (l0 : 11905 ≤ n) (r0 : n < 12001) : 2 ≤ a133364 n := by
  rcases Nat.lt_or_ge n 11953 with r1 | l1
  · rcases Nat.lt_or_ge n 11929 with r2 | l2
    · rcases Nat.lt_or_ge n 11917 with r3 | l3
      · rcases Nat.lt_or_ge n 11911 with r4 | l4
        · rcases Nat.lt_or_ge n 11908 with r5 | l5
          · rcases Nat.lt_or_ge n 11907 with r6 | l6
            · rcases Nat.lt_or_ge n 11906 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l0) g8 g72 (by decide) p11897 rfl p11833 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g225 (by decide) p11897 rfl p11681 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g100 (by decide) p11903 rfl p11807 rfl
          · rcases Nat.lt_or_ge n 11910 with r6 | l6
            · rcases Nat.lt_or_ge n 11909 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g125 (by decide) p11827 rfl p11783 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g108 g288 (by decide) p11801 rfl p11621 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g121 (by decide) p11909 rfl p11789 rfl
        · rcases Nat.lt_or_ge n 11914 with r5 | l5
          · rcases Nat.lt_or_ge n 11913 with r6 | l6
            · rcases Nat.lt_or_ge n 11912 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g72 (by decide) p11903 rfl p11839 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g25 (by decide) p11903 rfl p11887 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g16 (by decide) p11909 rfl p11897 rfl
          · rcases Nat.lt_or_ge n 11916 with r6 | l6
            · rcases Nat.lt_or_ge n 11915 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g81 (by decide) p11887 rfl p11833 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g108 g196 (by decide) p11807 rfl p11719 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g49 g1225 (by decide) p11867 rfl p10691 rfl
      · rcases Nat.lt_or_ge n 11923 with r4 | l4
        · rcases Nat.lt_or_ge n 11920 with r5 | l5
          · rcases Nat.lt_or_ge n 11919 with r6 | l6
            · rcases Nat.lt_or_ge n 11918 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g8 g128 (by decide) p11909 rfl p11789 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g675 (by decide) p11909 rfl p11243 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g32 (by decide) p11903 rfl p11887 rfl
          · rcases Nat.lt_or_ge n 11922 with r6 | l6
            · rcases Nat.lt_or_ge n 11921 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g243 (by decide) p11839 rfl p11677 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g100 g108 (by decide) p11821 rfl p11813 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g25 g121 (by decide) p11897 rfl p11801 rfl
        · rcases Nat.lt_or_ge n 11926 with r5 | l5
          · rcases Nat.lt_or_ge n 11925 with r6 | l6
            · rcases Nat.lt_or_ge n 11924 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g36 g144 (by decide) p11887 rfl p11779 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g27 (by decide) p11923 rfl p11897 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g968 (by decide) p11909 rfl p10957 rfl
          · rcases Nat.lt_or_ge n 11928 with r6 | l6
            · rcases Nat.lt_or_ge n 11927 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g125 g225 (by decide) p11801 rfl p11701 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g64 (by decide) p11923 rfl p11863 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g1 g25 (by decide) p11927 rfl p11903 rfl
    · rcases Nat.lt_or_ge n 11941 with r3 | l3
      · rcases Nat.lt_or_ge n 11935 with r4 | l4
        · rcases Nat.lt_or_ge n 11932 with r5 | l5
          · rcases Nat.lt_or_ge n 11931 with r6 | l6
            · rcases Nat.lt_or_ge n 11930 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g32 g108 (by decide) p11897 rfl p11821 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g27 g343 (by decide) p11903 rfl p11587 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g8 (by decide) p11927 rfl p11923 rfl
          · rcases Nat.lt_or_ge n 11934 with r6 | l6
            · rcases Nat.lt_or_ge n 11933 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g125 (by decide) p11923 rfl p11807 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g36 g100 (by decide) p11897 rfl p11833 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g25 (by decide) p11933 rfl p11909 rfl
        · rcases Nat.lt_or_ge n 11938 with r5 | l5
          · rcases Nat.lt_or_ge n 11937 with r6 | l6
            · rcases Nat.lt_or_ge n 11936 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g32 (by decide) p11927 rfl p11903 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g27 (by decide) p11927 rfl p11909 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g256 (by decide) p11933 rfl p11681 rfl
          · rcases Nat.lt_or_ge n 11940 with r6 | l6
            · rcases Nat.lt_or_ge n 11939 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g125 g441 (by decide) p11813 rfl p11497 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g36 (by decide) p11923 rfl p11903 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g1 g343 (by decide) p11939 rfl p11597 rfl
      · rcases Nat.lt_or_ge n 11947 with r4 | l4
        · rcases Nat.lt_or_ge n 11944 with r5 | l5
          · rcases Nat.lt_or_ge n 11943 with r6 | l6
            · rcases Nat.lt_or_ge n 11942 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g8 g32 (by decide) p11933 rfl p11909 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g9 (by decide) p11941 rfl p11933 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g16 (by decide) p11939 rfl p11927 rfl
          · rcases Nat.lt_or_ge n 11946 with r6 | l6
            · rcases Nat.lt_or_ge n 11945 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g81 g225 (by decide) p11863 rfl p11719 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g36 (by decide) p11941 rfl p11909 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g49 g125 (by decide) p11897 rfl p11821 rfl
        · rcases Nat.lt_or_ge n 11950 with r5 | l5
          · rcases Nat.lt_or_ge n 11949 with r6 | l6
            · rcases Nat.lt_or_ge n 11948 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g108 (by decide) p11939 rfl p11839 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g25 (by decide) p11939 rfl p11923 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g16 (by decide) p11941 rfl p11933 rfl
          · rcases Nat.lt_or_ge n 11952 with r6 | l6
            · rcases Nat.lt_or_ge n 11951 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g27 (by decide) p11941 rfl p11923 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g64 g144 (by decide) p11887 rfl p11807 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l6) g25 g49 (by decide) p11927 rfl p11903 rfl
  · rcases Nat.lt_or_ge n 11977 with r2 | l2
    · rcases Nat.lt_or_ge n 11965 with r3 | l3
      · rcases Nat.lt_or_ge n 11959 with r4 | l4
        · rcases Nat.lt_or_ge n 11956 with r5 | l5
          · rcases Nat.lt_or_ge n 11955 with r6 | l6
            · rcases Nat.lt_or_ge n 11954 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l1) g1296 g1352 (by decide) p10657 rfl p10601 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g27 (by decide) p11953 rfl p11927 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g32 (by decide) p11939 rfl p11923 rfl
          · rcases Nat.lt_or_ge n 11958 with r6 | l6
            · rcases Nat.lt_or_ge n 11957 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g125 g225 (by decide) p11831 rfl p11731 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p11953 rfl p11941 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g25 g49 (by decide) p11933 rfl p11909 rfl
        · rcases Nat.lt_or_ge n 11962 with r5 | l5
          · rcases Nat.lt_or_ge n 11961 with r6 | l6
            · rcases Nat.lt_or_ge n 11960 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g32 g36 (by decide) p11927 rfl p11923 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g27 (by decide) p11959 rfl p11933 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g64 (by decide) p11953 rfl p11897 rfl
          · rcases Nat.lt_or_ge n 11964 with r6 | l6
            · rcases Nat.lt_or_ge n 11963 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g243 (by decide) p11953 rfl p11719 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g36 (by decide) p11959 rfl p11927 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g25 g125 (by decide) p11939 rfl p11839 rfl
      · rcases Nat.lt_or_ge n 11971 with r4 | l4
        · rcases Nat.lt_or_ge n 11968 with r5 | l5
          · rcases Nat.lt_or_ge n 11967 with r6 | l6
            · rcases Nat.lt_or_ge n 11966 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g32 g144 (by decide) p11933 rfl p11821 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g27 (by decide) p11941 rfl p11939 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g64 (by decide) p11959 rfl p11903 rfl
          · rcases Nat.lt_or_ge n 11970 with r6 | l6
            · rcases Nat.lt_or_ge n 11969 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g27 (by decide) p11959 rfl p11941 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g36 (by decide) p11953 rfl p11933 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g169 (by decide) p11969 rfl p11801 rfl
        · rcases Nat.lt_or_ge n 11974 with r5 | l5
          · rcases Nat.lt_or_ge n 11973 with r6 | l6
            · rcases Nat.lt_or_ge n 11972 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g32 g108 (by decide) p11939 rfl p11863 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g1 g49 (by decide) p11971 rfl p11923 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g32 (by decide) p11969 rfl p11941 rfl
          · rcases Nat.lt_or_ge n 11976 with r6 | l6
            · rcases Nat.lt_or_ge n 11975 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g243 g675 (by decide) p11731 rfl p11299 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g4 g16 (by decide) p11971 rfl p11959 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l6) g49 g169 (by decide) p11927 rfl p11807 rfl
    · rcases Nat.lt_or_ge n 11989 with r3 | l3
      · rcases Nat.lt_or_ge n 11983 with r4 | l4
        · rcases Nat.lt_or_ge n 11980 with r5 | l5
          · rcases Nat.lt_or_ge n 11979 with r6 | l6
            · rcases Nat.lt_or_ge n 11978 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l2) g8 g36 (by decide) p11969 rfl p11941 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g25 (by decide) p11969 rfl p11953 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g8 g196 (by decide) p11971 rfl p11783 rfl
          · rcases Nat.lt_or_ge n 11982 with r6 | l6
            · rcases Nat.lt_or_ge n 11981 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g9 g27 (by decide) p11971 rfl p11953 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g324 (by decide) p11909 rfl p11657 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g1 g49 (by decide) p11981 rfl p11933 rfl
        · rcases Nat.lt_or_ge n 11986 with r5 | l5
          · rcases Nat.lt_or_ge n 11985 with r6 | l6
            · rcases Nat.lt_or_ge n 11984 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g144 g200 (by decide) p11839 rfl p11783 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g25 g81 (by decide) p11959 rfl p11903 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g16 (by decide) p11981 rfl p11969 rfl
          · rcases Nat.lt_or_ge n 11988 with r6 | l6
            · rcases Nat.lt_or_ge n 11987 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g243 (by decide) p11959 rfl p11743 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g16 g64 (by decide) p11971 rfl p11923 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l6) g1 g49 (by decide) p11987 rfl p11939 rfl
      · rcases Nat.lt_or_ge n 11995 with r4 | l4
        · rcases Nat.lt_or_ge n 11992 with r5 | l5
          · rcases Nat.lt_or_ge n 11991 with r6 | l6
            · rcases Nat.lt_or_ge n 11990 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l3) g8 g36 (by decide) p11981 rfl p11953 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g49 (by decide) p11981 rfl p11941 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g4 g32 (by decide) p11987 rfl p11959 rfl
          · rcases Nat.lt_or_ge n 11994 with r6 | l6
            · rcases Nat.lt_or_ge n 11993 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g125 g441 (by decide) p11867 rfl p11551 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g216 g400 (by decide) p11777 rfl p11593 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l6) g25 g361 (by decide) p11969 rfl p11633 rfl
        · rcases Nat.lt_or_ge n 11998 with r5 | l5
          · rcases Nat.lt_or_ge n 11997 with r6 | l6
            · rcases Nat.lt_or_ge n 11996 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l4) g8 g36 (by decide) p11987 rfl p11959 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g9 g25 (by decide) p11987 rfl p11971 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6) g16 g64 (by decide) p11981 rfl p11933 rfl
          · rcases Nat.lt_or_ge n 12000 with r6 | l6
            · rcases Nat.lt_or_ge n 11999 with r7 | l7
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l5) g27 g1089 (by decide) p11971 rfl p10909 rfl
              · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l7) g72 g216 (by decide) p11927 rfl p11783 rfl
            · exact L hge (Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l6) g169 g343 (by decide) p11831 rfl p11657 rfl

theorem OMA.solution : OMA.R_oeis_a286302_R1.H1 := by
  intro n hn1 hn2
  have l0 : 10405 ≤ n := hn1
  have r0 : n < 12001 := Nat.lt_succ_of_le hn2
  rcases Nat.lt_or_ge n 11205 with r1 | l1
  · rcases Nat.lt_or_ge n 10805 with r2 | l2
    · rcases Nat.lt_or_ge n 10605 with r3 | l3
      · rcases Nat.lt_or_ge n 10505 with r4 | l4
        · exact c0 n hn1 l0 r4
        · exact c1 n hn1 l4 r3
      · rcases Nat.lt_or_ge n 10705 with r4 | l4
        · exact c2 n hn1 l3 r4
        · exact c3 n hn1 l4 r2
    · rcases Nat.lt_or_ge n 11005 with r3 | l3
      · rcases Nat.lt_or_ge n 10905 with r4 | l4
        · exact c4 n hn1 l2 r4
        · exact c5 n hn1 l4 r3
      · rcases Nat.lt_or_ge n 11105 with r4 | l4
        · exact c6 n hn1 l3 r4
        · exact c7 n hn1 l4 r1
  · rcases Nat.lt_or_ge n 11605 with r2 | l2
    · rcases Nat.lt_or_ge n 11405 with r3 | l3
      · rcases Nat.lt_or_ge n 11305 with r4 | l4
        · exact c8 n hn1 l1 r4
        · exact c9 n hn1 l4 r3
      · rcases Nat.lt_or_ge n 11505 with r4 | l4
        · exact c10 n hn1 l3 r4
        · exact c11 n hn1 l4 r2
    · rcases Nat.lt_or_ge n 11805 with r3 | l3
      · rcases Nat.lt_or_ge n 11705 with r4 | l4
        · exact c12 n hn1 l2 r4
        · exact c13 n hn1 l4 r3
      · rcases Nat.lt_or_ge n 11905 with r4 | l4
        · exact c14 n hn1 l3 r4
        · exact c15 n hn1 l4 r0
