import OMAReductions.R_oeis_a117069_R1

-- Step oeis-a117069.R1.H1: hypothesis H1 of reduction oeis-a117069.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a117069_R1_H1

open OMA.S_oeis_a117069

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => p * p > n || n % p != 0)

private lemma smallPrimes_cover : ∀ q < 45, q.Prime → q ∈ smallPrimes := by decide
private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private lemma isPrimeB_iff {n : ℕ} (hn : n < 45 * 45) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h2, hall⟩ := h
    by_contra hnp
    have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hqsq : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp; nlinarith
    have hqlt : n.minFac < 45 := by nlinarith
    rcases hall n.minFac (smallPrimes_cover n.minFac hqlt hq) with hgt | hndvd
    · omega
    · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hn_p
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hn_p.two_le, fun p hp => ?_⟩
    by_cases hgt : p * p > n
    · exact Or.inl hgt
    · right
      intro hmod
      have hp_prime := smallPrimes_prime p hp
      rcases hn_p.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
      · exact hp_prime.ne_one h1
      · have hp2 := hp_prime.two_le; nlinarith

private def primes301 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993]

private lemma primes301_eq : primes301 = (List.range 1994).filter isPrimeB := by decide +kernel

private lemma count_prime_eq (x : ℕ) (hx : x ≤ 1994) :
    Nat.count Nat.Prime x = ((List.range x).filter isPrimeB).length := by
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Nat.count_succ, List.range_succ, List.filter_append, List.length_append, ih (by omega)]
    have hk : k < 45 * 45 := by omega
    by_cases hp : k.Prime
    · have hb : isPrimeB k = true := (isPrimeB_iff hk).mpr hp
      simp [hp, hb]
    · have hb : isPrimeB k = false := by
        cases h : isPrimeB k
        · rfl
        · exact absurd ((isPrimeB_iff hk).mp h) hp
      simp [hp, hb]

private lemma filter_range_getD_count (n : ℕ) :
    ∀ (i : ℕ), i < ((List.range n).filter isPrimeB).length →
      ((List.range (((List.range n).filter isPrimeB).getD i 0)).filter isPrimeB).length = i := by
  induction n with
  | zero => intro i hi; simp at hi
  | succ k ih =>
    intro i hi
    rw [List.range_succ, List.filter_append] at hi ⊢
    by_cases hb : isPrimeB k = true
    · simp only [List.filter_cons, hb, ↓reduceIte, List.filter_nil] at hi ⊢
      by_cases hlt : i < ((List.range k).filter isPrimeB).length
      · rw [List.getD_append _ _ _ _ hlt]
        exact ih i hlt
      · have heq : i = ((List.range k).filter isPrimeB).length := by simp at hi; omega
        subst heq
        rw [List.getD_append_right _ _ _ _ le_rfl]
        simp
    · simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil] at hi ⊢
      exact ih i hi

private lemma primes301_len : primes301.length = 301 := by decide +kernel
private lemma nth_prime_eq (i : ℕ) (hi : i < 301) :
    Nat.nth Nat.Prime i = primes301.getD i 0 := by
  have hi' : i < primes301.length := by rw [primes301_len]; omega
  set p := primes301.getD i 0
  have hp_mem : p ∈ (List.range 1994).filter isPrimeB := by
    rw [← primes301_eq]
    dsimp only [p]
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'
  simp only [List.mem_filter, List.mem_range] at hp_mem
  have hp_prime : p.Prime := (isPrimeB_iff (by omega)).mp hp_mem.2
  have hcnt : Nat.count Nat.Prime p = i := by
    rw [count_prime_eq p (by omega)]
    have h1 := filter_range_getD_count 1994 i (by rw [← primes301_eq]; exact hi')
    simpa only [← primes301_eq] using h1
  rw [← hcnt]
  exact Nat.nth_count hp_prime

private def diffRow : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | x :: y :: rest => Nat.dist y x :: diffRow (y :: rest)

private lemma diffRow_length : ∀ l : List ℕ, (diffRow l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by
    simp only [diffRow, List.length_cons]
    have ih := diffRow_length (y :: rest)
    simp only [List.length_cons] at ih
    omega

private lemma diffRow_getD : ∀ (l : List ℕ) (i : ℕ), i + 1 < l.length →
    (diffRow l).getD i 0 = Nat.dist (l.getD (i + 1) 0) (l.getD i 0)
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | x :: y :: rest, 0, _ => by simp [diffRow]
  | x :: y :: rest, i + 1, hi => by
    simp only [diffRow, List.getD_cons_succ]
    exact diffRow_getD (y :: rest) i (by simp only [List.length_cons] at hi ⊢; omega)

private def row : ℕ → List ℕ
  | 0 => primes301.map (fun p => p * p)
  | j + 1 => diffRow (row j)

private lemma row_length (j : ℕ) : (row j).length = 301 - j := by
  induction j with
  | zero => simp [row, primes301_len]
  | succ j ih =>
    rw [row, diffRow_length, ih]
    omega

private lemma row_getD_eq_D (j : ℕ) : ∀ i, i + j < 301 → (row j).getD i 0 = D j i := by
  induction j with
  | zero =>
    intro i hi
    simp only [row, D]
    have hlen : primes301.length = 301 := primes301_len
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_map]
    rw [nth_prime_eq i (by omega), List.getD_eq_getElem _ _ (by omega), pow_two]
  | succ j ih =>
    intro i hi
    simp only [row, D]
    rw [diffRow_getD (row j) i (by rw [row_length]; omega)]
    rw [ih (i + 1) (by omega), ih i (by omega)]

private def leads300 : List ℕ := [5, 11, 3, 37, 21, 13, 5, 3, 13, 5, 3, 5, 11, 3, 5, 11, 5, 11, 5, 3, 5, 107, 91, 59, 43, 27, 11, 5, 11, 669, 11, 621, 13, 499, 13, 451, 13, 355, 13, 331, 11, 213, 13, 163, 11, 69, 13, 19, 13, 5, 11, 3, 5, 3, 5, 3, 5, 3, 5, 11, 5, 195, 19, 157, 19, 61, 19, 61, 19, 3, 5, 3, 13, 5, 3, 5, 11, 93, 11, 45, 13, 27, 11, 3, 5, 3, 13, 5, 3, 13, 5, 11, 3, 13, 3, 5, 3, 5, 11, 5, 3, 13, 3, 5, 11, 5, 11, 5, 11, 5, 11, 3, 5, 11, 5, 11, 3, 5, 3, 5, 3, 5, 3, 5, 11, 3, 13, 3, 13, 3, 13, 5, 11, 5, 3, 5, 11, 3, 5, 11, 5, 3, 13, 3, 5, 3, 5, 3, 5, 3, 13, 3, 13, 3, 13, 3, 13, 3, 5, 11, 3, 13, 3, 5, 11, 3, 13, 5, 3, 13, 3, 5, 11, 5, 11, 5, 11, 3, 13, 3, 5, 3, 13, 5, 11, 5, 11, 3, 13, 5, 11, 5, 11, 5, 11, 5, 11, 5, 3, 5, 3, 13, 3, 13, 5, 11, 5, 3, 5, 3, 13, 5, 3, 5, 3, 13, 5, 11, 3, 13, 3, 13, 3, 13, 3, 13, 3, 13, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 13, 3, 365, 349, 5, 11, 309, 293, 3, 5, 35, 27, 11, 5, 11, 5, 11, 3, 13, 5, 11, 5, 11, 3, 5, 11, 5, 3, 5, 3, 5, 11, 3, 13, 3, 5, 3, 13, 3, 13, 5, 11, 3, 13, 5, 11, 3, 5, 11, 5, 3, 5, 11, 3, 5, 3, 13, 3]

private lemma leads300_len : leads300.length = 300 := by decide +kernel

private lemma leads300_eq :
    leads300 = (List.range 300).map (fun i => (row (i + 1)).getD 0 0) := by
  decide +kernel

private lemma leads300_lt : leads300.all (fun v => v < 45 * 45) = true := by decide +kernel

private lemma leads300_getD (j : ℕ) (hj1 : 1 ≤ j) (hj300 : j ≤ 300) :
    leads300.getD (j - 1) 0 = a j := by
  rw [leads300_eq]
  have hlt : j - 1 < ((List.range 300).map (fun i => (row (i + 1)).getD 0 0)).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range]
  rw [show j - 1 + 1 = j by omega]
  exact row_getD_eq_D j 0 (by omega)

private lemma checkPe :
    (List.range 300).all (fun i =>
      let t := leads300.take (i + 1)
      t.countP (fun v => 1 < v && !isPrimeB v) < t.countP isPrimeB) = true := by
  decide +kernel

private lemma countP_take_eq_filter_Icc (n : ℕ) (hn300 : n ≤ 300) (P : ℕ → Bool) :
    (leads300.take n).countP P =
      ((Finset.Icc 1 n).filter (fun j => P (a j) = true)).card := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hlen : leads300.length = 300 := leads300_len
    have htk : leads300.take (k + 1) = leads300.take k ++ [leads300.getD k 0] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      congr 1
      rw [List.getD_eq_getElem _ _ (by omega)]
    rw [htk, List.countP_append, ih (by omega)]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.filter_insert]
    have ha : leads300.getD k 0 = a (k + 1) := leads300_getD (k + 1) (by omega) (by omega)
    rw [ha]
    by_cases hP : P (a (k + 1)) = true
    · rw [if_pos hP, Finset.card_insert_of_notMem (by simp [hnot])]
      simp [hP]
    · rw [if_neg hP]
      have hPf : P (a (k + 1)) = false := Bool.eq_false_iff.mpr hP
      simp [hPf]

theorem h1 : OMA.R_oeis_a117069_R1.H1 := by
  intro n hn0 hn300
  have hck := List.all_eq_true.mp checkPe (n - 1) (List.mem_range.mpr (by omega))
  rw [show n - 1 + 1 = n by omega] at hck
  simp only [decide_eq_true_eq] at hck
  rw [countP_take_eq_filter_Icc n hn300, countP_take_eq_filter_Icc n hn300] at hck
  have hlt_a : ∀ j ∈ Finset.Icc 1 n, a j < 45 * 45 := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have ha := leads300_getD j hj.1 (by omega)
    rw [← ha]
    have hlen : leads300.length = 300 := leads300_len
    rw [List.getD_eq_getElem _ _ (by omega)]
    have hmem := List.getElem_mem (l := leads300) (n := j - 1) (by omega)
    simpa using List.all_eq_true.mp leads300_lt _ hmem
  have h1 : (Finset.Icc 1 n).filter (fun j => 1 < a j ∧ ¬ (a j).Prime) =
      (Finset.Icc 1 n).filter (fun j => (1 < a j && !isPrimeB (a j)) = true) := by
    ext j
    simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨hj, hgt, hnp⟩
      refine ⟨hj, hgt, ?_⟩
      cases hb : isPrimeB (a j)
      · rfl
      · exact absurd ((isPrimeB_iff (hlt_a j hj)).mp hb) hnp
    · rintro ⟨hj, hgt, hbf⟩
      exact ⟨hj, hgt, fun hp => by rw [(isPrimeB_iff (hlt_a j hj)).mpr hp] at hbf; exact Bool.noConfusion hbf⟩
  have h2 : (Finset.Icc 1 n).filter (fun j => (a j).Prime) =
      (Finset.Icc 1 n).filter (fun j => isPrimeB (a j) = true) := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hp⟩; exact ⟨hj, (isPrimeB_iff (hlt_a j hj)).mpr hp⟩
    · rintro ⟨hj, hb⟩; exact ⟨hj, (isPrimeB_iff (hlt_a j hj)).mp hb⟩
  rw [h1, h2]
  exact hck

end OMA.P_oeis_a117069_R1_H1

theorem OMA.solution : OMA.R_oeis_a117069_R1.H1 :=
  OMA.P_oeis_a117069_R1_H1.h1
