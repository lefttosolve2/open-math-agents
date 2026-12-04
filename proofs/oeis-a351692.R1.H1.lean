import OMAReductions.R_oeis_a351692_R1

open OMA.S_oeis_a351692

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private lemma smallPrimes_cover : ∀ q < 74, q.Prime → q ∈ smallPrimes := by decide +kernel
private lemma smallPrimes_ge2 : ∀ q ∈ smallPrimes, 2 ≤ q := by decide +kernel

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 5476) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 74 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private lemma isPrimeB_complete (p : ℕ) (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun q hq => ?_⟩
  by_cases hlt : p < q * q
  · exact Or.inl hlt
  · right
    intro hmod
    have hq2 := smallPrimes_ge2 q hq
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · omega
    · nlinarith

private def primes400 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
  1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
  1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
  1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
  2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
  2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741
]

private def checkSeq : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, _, _, [] => true
  | fuel + 1, m, c, p :: rest =>
    if isPrimeB m then
      decide (m = p ∧ m < 5476) && checkSeq fuel (m + 1) (c + 1) rest
    else
      decide (m < 5476) && checkSeq fuel (m + 1) c (p :: rest)

private lemma checkSeq_sound : ∀ (fuel m c : ℕ) (L : List ℕ),
    c = Nat.count Nat.Prime m →
    checkSeq fuel m c L = true →
    ∀ j : ℕ, j < L.length → Nat.nth Nat.Prime (c + j) = L.getD j 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro m c L _ h j hj
    cases L with
    | nil => simp at hj
    | cons _ _ => simp [checkSeq] at h
  | succ f ih =>
    intro m c L hc h j hj
    cases L with
    | nil => simp at hj
    | cons p rest =>
      simp only [checkSeq] at h
      split_ifs at h with hpb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨rfl, hmlt⟩, hrest⟩
        have hmp : m.Prime := isPrimeB_sound m hmlt hpb
        have hc' : c + 1 = Nat.count Nat.Prime (m + 1) := by
          rw [Nat.count_succ, if_pos hmp, hc]
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          rw [hc]; exact Nat.nth_count hmp
        | succ j' =>
          simp only [List.getD_cons_succ]
          simp only [List.length_cons] at hj
          rw [show c + (j' + 1) = (c + 1) + j' by omega]
          exact ih (m + 1) (c + 1) rest hc' hrest j' (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨hmlt, hrest⟩
        have hnp : ¬ m.Prime := fun hp => hpb (isPrimeB_complete m hp)
        have hc' : c = Nat.count Nat.Prime (m + 1) := by
          rw [Nat.count_succ, if_neg hnp, hc, add_zero]
        exact ih (m + 1) c (p :: rest) hc' hrest j hj

private lemma primes400_ok : checkSeq 2746 0 0 primes400 = true := by decide +kernel
private lemma primes400_len : primes400.length = 400 := by decide +kernel

private lemma prime_eq_table (i : ℕ) (hi1 : 1 ≤ i) (hi400 : i ≤ 400) :
    prime i = primes400.getD (i - 1) 0 := by
  unfold prime
  have h := checkSeq_sound 2746 0 0 primes400 (by simp) primes400_ok (i - 1)
  rw [primes400_len, Nat.zero_add] at h
  exact h (by omega)

private def excList : List ℕ := [1, 5, 7, 14, 16, 17, 18, 19, 33, 34, 43, 54, 77, 78, 80, 101, 127]

private def witnesses : List ℕ := [
  0, 0, 1, 1, 1, 0, 3, 0, 5, 5, 2, 6, 3, 5, 0, 4, 0, 0, 0, 0, 2, 19, 21, 2, 5,
  18, 8, 24, 9, 12, 1, 1, 21, 0, 0, 23, 20, 34, 3, 28, 21, 12, 10, 0, 37, 33, 14, 4, 9, 35,
  22, 14, 23, 1, 0, 18, 19, 21, 4, 39, 22, 16, 1, 8, 6, 42, 8, 16, 45, 31, 50, 40, 43, 18, 17,
  32, 38, 0, 0, 26, 0, 44, 1, 62, 12, 4, 25, 24, 56, 47, 14, 26, 19, 33, 80, 18, 18, 9, 69, 66,
  3, 0, 39, 35, 11, 100, 12, 23, 35, 50, 16, 8, 20, 2, 101, 55, 63, 45, 7, 26, 9, 25, 36, 24, 23,
  17, 27, 0, 17, 3, 28, 74, 128, 29, 51, 108, 8, 1, 1, 29, 19, 15, 15, 23, 54, 64, 13, 76, 43, 33,
  5, 27, 31, 56, 44, 5, 46, 1, 1, 5, 116, 50, 7, 56, 43, 18, 3, 41, 2, 25, 11, 16, 10, 20, 12,
  31, 31, 31, 1, 17, 2, 33, 60, 55, 3, 47, 11, 25, 40, 5, 43, 5, 80, 7, 27, 36, 21, 12, 90, 65,
  101
]

private def checkExcRow (P : List ℕ) (n : ℕ) : Bool :=
  (List.range n).all (fun k =>
    decide (k = 0) ||
      !isPrimeB (P.getD (n - 1) 0 + 2 * P.getD (n - k - 1) 0) ||
      !isPrimeB (P.getD (n - 1) 0 + 2 * P.getD (n + k - 1) 0))

private def checkFrom : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | n, k :: rest, P =>
    (if n = 0 then true
     else if excList.contains n then checkExcRow P n
     else
       let v1 := P.getD (n - 1) 0 + 2 * P.getD (n - k - 1) 0
       let v2 := P.getD (n - 1) 0 + 2 * P.getD (n + k - 1) 0
       decide (1 ≤ k ∧ k < n ∧ v1 < 5476 ∧ v2 < 5476) &&
         isPrimeB v1 && isPrimeB v2) &&
      checkFrom (n + 1) rest P

private lemma checkExcRow_sound (P : List ℕ)
    (hP : ∀ i, 1 ≤ i → i ≤ 400 → prime i = P.getD (i - 1) 0)
    (n : ℕ) (hn1 : 1 ≤ n) (hn200 : n ≤ 200) (h : checkExcRow P n = true) :
    ¬ ∃ k, IsWitness n k := by
  simp only [checkExcRow, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  rintro ⟨k, hk1, hkn, hp1, hp2⟩
  have hr := h k hkn
  have h1 : prime n = P.getD (n - 1) 0 := hP n hn1 (by omega)
  have h2 : prime (n - k) = P.getD (n - k - 1) 0 := hP (n - k) (by omega) (by omega)
  have h3 : prime (n + k) = P.getD (n + k - 1) 0 := hP (n + k) (by omega) (by omega)
  rw [h1, h2] at hp1
  rw [h1, h3] at hp2
  rcases hr with (hk0 | hf1) | hf2
  · omega
  · rw [isPrimeB_complete _ hp1] at hf1; cases hf1
  · rw [isPrimeB_complete _ hp2] at hf2; cases hf2

private lemma checkFrom_sound : ∀ (i : ℕ) (L P : List ℕ),
    (∀ m, 1 ≤ m → m ≤ 400 → prime m = P.getD (m - 1) 0) →
    checkFrom i L P = true →
    ∀ n : ℕ, i ≤ n → n < i + L.length → n ≤ 200 →
      ((1 ≤ n ∧ ¬ ∃ k, IsWitness n k) ↔
        n ∈ ({1, 5, 7, 14, 16, 17, 18, 19, 33, 34, 43, 54, 77, 78, 80, 101, 127} : Set ℕ)) := by
  intro i L P hP
  induction L generalizing i with
  | nil => intro _ n h1 h2 _; simp at h2; omega
  | cons k tl ih =>
    intro h n h1 h2 hn200
    simp only [checkFrom, Bool.and_eq_true] at h
    rcases h with ⟨hnow, hrest⟩
    by_cases hni : n = i
    · subst hni
      have hexc_iff : excList.contains n = true ↔
          n ∈ ({1, 5, 7, 14, 16, 17, 18, 19, 33, 34, 43, 54, 77, 78, 80, 101, 127} : Set ℕ) := by
        rw [List.contains_eq_mem, decide_eq_true_eq]
        simp [excList]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [if_neg hn0] at hnow
        by_cases hexc : excList.contains n = true
        · rw [if_pos hexc] at hnow
          have hnw := checkExcRow_sound P hP n (by omega) hn200 hnow
          exact ⟨fun _ => hexc_iff.mp hexc, fun _ => ⟨by omega, hnw⟩⟩
        · rw [if_neg hexc] at hnow
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hnow
          rcases hnow with ⟨⟨⟨hk1, hkn, hv1b, hv2b⟩, hv1p⟩, hv2p⟩
          have hwit : ∃ k, IsWitness n k := by
            refine ⟨k, hk1, hkn, ?_, ?_⟩
            · rw [hP n (by omega) (by omega), hP (n - k) (by omega) (by omega)]
              exact isPrimeB_sound _ hv1b hv1p
            · rw [hP n (by omega) (by omega), hP (n + k) (by omega) (by omega)]
              exact isPrimeB_sound _ hv2b hv2p
          exact ⟨fun h => absurd hwit h.2, fun h => absurd (hexc_iff.mpr h) hexc⟩
    · simp only [List.length_cons] at h2
      exact ih (i + 1) hrest n (by omega) (by omega) hn200

private lemma witnesses_ok : checkFrom 0 witnesses primes400 = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 201 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a351692_R1.H1 := by
  intro n hle
  have h := checkFrom_sound 0 witnesses primes400 prime_eq_table witnesses_ok n (Nat.zero_le n)
  rw [witnesses_len] at h
  exact h (by omega) hle
