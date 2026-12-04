import OMAReductions.R_oeis_a228428_R1

open OMA.S_oeis_a228428

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481]

private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private lemma tinyPrimes_ge2 : ∀ r ∈ tinyPrimes, 2 ≤ r := by decide +kernel

private def isSmallPrimeB (q : ℕ) : Bool :=
  decide (2 ≤ q) && tinyPrimes.all (fun r => decide (q < r * r ∨ q % r ≠ 0))

private lemma prime_imp_isSmallPrimeB (q : ℕ) (hq : q.Prime) : isSmallPrimeB q = true := by
  simp only [isSmallPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hq.two_le, fun r hr => ?_⟩
  by_cases hlt : q < r * r
  · exact Or.inl hlt
  · right
    intro hmod
    have hr2 := tinyPrimes_ge2 r hr
    have hdvd : r ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd r hdvd with rfl | rfl
    · omega
    · nlinarith

private lemma smallPrimes_cover_b : ∀ q < 1483, isSmallPrimeB q = true → q ∈ smallPrimes := by decide +kernel

private lemma smallPrimes_cover (q : ℕ) (hq : q < 1483) (hp : q.Prime) : q ∈ smallPrimes :=
  smallPrimes_cover_b q hq (prime_imp_isSmallPrimeB q hp)

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 2199289) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 1483 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private def witnesses : List (ℕ × ℕ) := [
  (1, 1), (1, 2), (2, 2), (4, 1), (2, 4), (4, 3), (3, 5), (5, 4), (6, 4), (1, 10), (2, 10), (8, 5), (10, 4), (8, 7), (7, 9),
  (13, 4), (10, 8), (5, 14), (19, 1), (13, 8), (14, 8), (9, 14), (11, 13), (12, 13), (15, 11), (8, 19), (11, 17), (12, 17), (11, 19), (16, 15),
  (22, 10), (20, 13), (14, 20), (16, 19), (10, 26), (17, 20), (6, 32), (20, 19), (22, 18), (16, 25), (23, 19), (21, 22), (27, 17), (16, 29), (19, 27),
  (24, 23), (31, 17), (25, 24), (19, 31), (25, 26), (27, 25), (21, 32), (22, 32), (28, 27), (30, 26), (28, 29), (31, 27), (25, 34), (19, 41), (32, 29),
  (27, 35), (25, 38), (26, 38), (28, 37), (34, 32), (33, 34), (31, 37), (37, 32), (39, 31), (33, 38), (23, 49), (41, 32), (39, 35), (37, 38), (42, 34),
  (61, 16), (38, 40), (41, 38), (43, 37), (41, 40), (39, 43), (48, 35), (46, 38), (49, 36), (46, 40), (28, 59), (35, 53), (45, 44), (47, 43), (45, 46),
  (43, 49), (41, 52), (55, 39), (37, 58), (50, 46), (44, 53), (51, 47), (52, 47), (51, 49), (49, 52), (47, 55), (53, 50), (55, 49), (61, 44), (54, 52),
  (52, 55), (58, 50), (52, 57), (54, 56), (49, 62), (58, 54), (60, 53), (50, 64), (49, 66), (79, 37), (56, 61), (63, 55), (69, 50), (47, 73), (60, 61),
  (63, 59), (61, 62), (51, 73), (64, 61), (67, 59), (53, 74), (70, 58), (44, 85), (66, 64), (61, 70), (82, 50), (68, 65), (39, 95), (64, 71), (71, 65),
  (69, 68), (74, 64), (69, 70), (67, 73), (68, 73), (74, 68), (69, 74), (71, 73), (61, 84), (78, 68), (88, 59), (71, 77), (81, 68), (74, 76), (77, 74),
  (54, 98), (76, 77), (79, 75), (81, 74), (71, 85), (84, 73), (90, 68), (85, 74), (79, 81), (72, 89), (82, 80), (76, 87), (91, 73), (89, 76), (86, 80),
  (76, 91), (86, 82), (85, 84), (91, 79), (97, 74), (87, 85), (76, 97), (94, 80), (88, 87), (75, 101), (89, 88), (91, 87), (97, 82), (91, 89), (89, 92),
  (94, 88), (85, 98), (90, 94), (81, 104), (107, 79), (97, 90), (90, 98), (100, 89), (98, 92), (93, 98), (107, 85), (93, 100), (94, 100), (92, 103), (90, 106),
  (108, 89), (106, 92), (84, 115), (99, 101), (101, 100), (98, 104), (100, 103), (122, 82), (108, 97), (106, 100), (101, 106), (106, 102), (105, 104), (107, 103), (105, 106),
  (114, 98), (121, 92), (115, 99), (108, 107), (110, 106), (109, 108), (106, 112), (101, 118), (107, 113), (120, 101), (107, 115), (120, 103), (130, 94), (92, 133), (115, 111),
  (109, 118), (131, 97), (125, 104), (111, 119), (124, 107), (119, 113), (121, 112), (134, 100), (113, 122), (126, 110), (124, 113), (114, 124), (117, 122), (134, 106), (121, 120),
  (126, 116), (109, 134), (110, 134), (117, 128), (127, 119), (121, 126), (126, 122), (124, 125), (122, 128), (124, 127), (142, 110), (129, 124), (126, 128), (113, 142), (134, 122),
  (124, 133), (131, 127), (125, 134), (138, 122), (136, 125), (134, 128), (136, 127), (122, 142), (133, 132), (130, 136), (133, 134), (143, 125), (120, 149), (127, 143), (140, 131),
  (126, 146), (136, 137), (119, 155), (141, 134), (139, 137), (144, 133), (183, 95), (140, 139), (142, 138), (141, 140), (142, 140), (141, 142), (147, 137), (149, 136), (142, 144),
  (136, 151), (154, 134), (140, 149), (154, 136), (140, 151), (142, 150), (145, 148), (151, 143), (152, 143), (150, 146), (148, 149), (154, 144), (141, 158), (163, 137)
]

private def checkFrom : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (x, y) :: rest =>
    decide (0 < x ∧ 0 < y ∧ n = x + y ∧ polygonal 99 x + polygonal 100 y < 2199289) &&
      isPrimeB (polygonal 99 x + polygonal 100 y) && checkFrom (n + 1) rest

private lemma checkFrom_sound : ∀ (k : ℕ) (L : List (ℕ × ℕ)),
    checkFrom k L = true →
    ∀ n : ℕ, k ≤ n → n < k + L.length →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  intro k L
  induction L generalizing k with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    intro h n h1 h2
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hx, hy, heq, hbd⟩, hpr⟩, hrest⟩
    by_cases hnk : n = k
    · subst hnk; exact ⟨x, y, hx, hy, heq, isPrimeB_sound _ hbd hpr⟩
    · simp only [List.length_cons] at h2
      exact ih (k + 1) hrest n (by omega) (by omega)

private lemma witnesses_ok : checkFrom 2 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 299 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a228428_R1.H1 := by
  intro n hle hgt
  have h := checkFrom_sound 2 witnesses witnesses_ok n (by omega)
  rw [witnesses_len] at h
  exact h (by omega)
