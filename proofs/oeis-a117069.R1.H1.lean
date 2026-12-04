import OMAReductions.R_oeis_a117069_R1

-- Proof of oeis-a117069.R1.H1
-- Credit: @walterreade

namespace OMA.P_oeis_a117069_R1_H1

open OMA.S_oeis_a117069

private def hasDivGo (n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 =>
    if d < 2 then false
    else if d < n && n % d == 0 then true
    else hasDivGo n d

private lemma hasDivGo_true_iff (n k : ℕ) :
    hasDivGo n k = true ↔ ∃ d, 2 ≤ d ∧ d < k ∧ d < n ∧ d ∣ n := by
  induction k with
  | zero => simp [hasDivGo]
  | succ d ih =>
    unfold hasDivGo
    by_cases hd2 : d < 2
    · rw [if_pos hd2]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨x, hx2, hxd, _, _⟩; omega
    · rw [if_neg hd2]
      by_cases hdiv : (decide (d < n) && (n % d == 0)) = true
      · rw [if_pos hdiv]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
        simp only [true_iff]
        exact ⟨d, by omega, by omega, hdiv.1, Nat.dvd_of_mod_eq_zero hdiv.2⟩
      · rw [if_neg hdiv, ih]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and] at hdiv
        constructor
        · rintro ⟨x, hx2, hxd, hxn, hxdvd⟩
          exact ⟨x, hx2, by omega, hxn, hxdvd⟩
        · rintro ⟨x, hx2, hxd, hxn, hxdvd⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hxd with hlt | rfl
          · exact ⟨x, hx2, hlt, hxn, hxdvd⟩
          · exact absurd (Nat.mod_eq_zero_of_dvd hxdvd) (hdiv hxn)

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && !(hasDivGo n 45)

private lemma isPrimeB_iff {n : ℕ} (hn : n < 45 * 45) :
    isPrimeB n = true ↔ Nat.Prime n := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hn2, hndiv⟩
    rw [Nat.prime_def_lt']
    refine ⟨hn2, fun m hm2 hmn hmdvd => ?_⟩
    have hnp : ¬ n.Prime := fun hp => by
      rcases hp.eq_one_or_self_of_dvd m hmdvd with h1 | h2 <;> omega
    have hmin_le : n.minFac * n.minFac ≤ n := by
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      simpa [sq] using hsq
    have hmin_lt_B : n.minFac < 45 := by nlinarith
    have hmin_ge2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmin_lt_n : n.minFac < n := by
      have : n.minFac * 2 ≤ n.minFac * n.minFac := Nat.mul_le_mul_left _ hmin_ge2
      omega
    have ht : hasDivGo n 45 = true :=
      (hasDivGo_true_iff n 45).mpr ⟨n.minFac, hmin_ge2, hmin_lt_B, hmin_lt_n, Nat.minFac_dvd n⟩
    rw [hndiv] at ht
    exact Bool.false_ne_true ht
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    cases h : hasDivGo n 45
    · rfl
    · obtain ⟨d, hd2, _, hdn, hddvd⟩ := (hasDivGo_true_iff n 45).mp h
      rcases hp.eq_one_or_self_of_dvd d hddvd with rfl | rfl <;> omega

private lemma count_prime_eq_filter_range {m : ℕ} (hm : m ≤ 45 * 45) :
    Nat.count Nat.Prime m = ((List.range m).filter isPrimeB).length := by
  rw [Nat.count_eq_card_filter_range]
  have heq : (Finset.range m).filter Nat.Prime =
      ((List.range m).filter isPrimeB).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
      List.mem_range]
    constructor
    · rintro ⟨hx, hp⟩; exact ⟨hx, (isPrimeB_iff (by omega)).mpr hp⟩
    · rintro ⟨hx, hp⟩; exact ⟨hx, (isPrimeB_iff (by omega)).mp hp⟩
  rw [heq, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]

private def primes301 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993]

private lemma primes301_ok :
    ∀ i : Fin 301,
      let p := primes301.getD i.val 0
      p < 45 * 45 ∧ isPrimeB p = true ∧
      ((List.range p).filter isPrimeB).length = i.val := by
  decide +kernel

private lemma nth_prime_eq {i : ℕ} (hi : i < 301) :
    Nat.nth Nat.Prime i = primes301.getD i 0 := by
  have h := primes301_ok ⟨i, hi⟩
  dsimp only at h
  have hp : Nat.Prime (primes301.getD i 0) := (isPrimeB_iff h.1).mp h.2.1
  have hcnt : Nat.count Nat.Prime (primes301.getD i 0) = i := by
    rw [count_prime_eq_filter_range (le_of_lt h.1), h.2.2]
  conv_lhs => rw [← hcnt]
  exact Nat.nth_count hp

private def diffRow : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | x :: y :: xs => Nat.dist y x :: diffRow (y :: xs)

private lemma diffRow_length (l : List ℕ) : (diffRow l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [diffRow, List.length_cons] at ih ⊢
      omega

private lemma diffRow_getD (l : List ℕ) :
    ∀ i : ℕ, i + 1 < l.length →
      (diffRow l).getD i 0 = Nat.dist (l.getD (i + 1) 0) (l.getD i 0) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    cases xs with
    | nil => intro i hi; simp at hi
    | cons y ys =>
      intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        simp only [diffRow, List.getD_cons_succ]
        exact ih i (by simp only [List.length_cons] at hi ⊢; omega)

private def iterRows : ℕ → List ℕ → List ℕ
  | 0, r => r
  | j + 1, r => iterRows j (diffRow r)

private lemma iterRows_succ (j : ℕ) (r : List ℕ) :
    iterRows (j + 1) r = diffRow (iterRows j r) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    simp only [iterRows]
    exact ih (diffRow r)

private lemma iterRows_length (j : ℕ) (r : List ℕ) :
    (iterRows j r).length = r.length - j := by
  induction j with
  | zero => simp [iterRows]
  | succ j ih =>
    rw [iterRows_succ, diffRow_length, ih]
    omega

private def row0 : List ℕ := primes301.map (fun p => p ^ 2)

private lemma row0_length : row0.length = 301 := by decide +kernel

private lemma row0_getD {i : ℕ} (hi : i < 301) :
    row0.getD i 0 = (primes301.getD i 0) ^ 2 := by
  have hlen : primes301.length = 301 := by decide +kernel
  unfold row0
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by omega : i < primes301.length), Option.map_some, Option.getD_some]

private lemma D_eq_iterRows :
    ∀ j i : ℕ, j + i < 301 → D j i = (iterRows j row0).getD i 0 := by
  intro j
  induction j with
  | zero =>
    intro i hi
    simp only [D, iterRows]
    rw [row0_getD (by omega), nth_prime_eq (by omega)]
  | succ j ih =>
    intro i hi
    simp only [D]
    rw [iterRows_succ, diffRow_getD (iterRows j row0) i (by rw [iterRows_length, row0_length]; omega)]
    rw [ih (i + 1) (by omega), ih i (by omega)]

private def leadingGo : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k + 1, r => r.headD 0 :: leadingGo k (diffRow r)

private lemma leadingGo_getD (k : ℕ) :
    ∀ (r : List ℕ) (j : ℕ), j < k → (leadingGo k r).getD j 0 = (iterRows j r).headD 0 := by
  induction k with
  | zero => intro r j hj; omega
  | succ k ih =>
    intro r j hj
    cases j with
    | zero => rfl
    | succ j =>
      simp only [leadingGo, List.getD_cons_succ, iterRows]
      exact ih (diffRow r) j (by omega)

private def leading301 : List ℕ := leadingGo 301 row0

private lemma a_eq_leading {j : ℕ} (hj : j ≤ 300) :
    a j = leading301.getD j 0 := by
  unfold a leading301
  rw [D_eq_iterRows j 0 (by omega), leadingGo_getD 301 row0 j (by omega)]
  cases iterRows j row0 <;> rfl

private lemma leading301_lt :
    ∀ j : Fin 301, 1 ≤ j.val → leading301.getD j.val 0 < 45 * 45 := by
  decide +kernel

private def countMarginOk : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | pr, co, idx, v :: vs =>
    let pr' := if isPrimeB v then pr + 1 else pr
    let co' := if decide (1 < v) && !(isPrimeB v) then co + 1 else co
    (if idx = 0 then true else decide (co' < pr')) && countMarginOk pr' co' (idx + 1) vs

private lemma leading301_counts_ok :
    ∀ n : Fin 301, 1 ≤ n.val →
      ((List.range n.val).filter (fun k =>
        let v := leading301.getD (k + 1) 0
        decide (1 < v) && !(isPrimeB v))).length <
      ((List.range n.val).filter (fun k => isPrimeB (leading301.getD (k + 1) 0))).length := by
  decide +kernel

end OMA.P_oeis_a117069_R1_H1

theorem OMA.solution : OMA.R_oeis_a117069_R1.H1 := by
  intro n hn0 hn300
  have hcard_eq : ∀ (P : ℕ → Prop) [DecidablePred P] (Q : ℕ → Bool),
      (∀ k < n, P (k + 1) ↔ Q k = true) →
      ((Finset.Icc 1 n).filter P).card = ((List.range n).filter Q).length := by
    intro P _ Q hPQ
    have himg : (Finset.Icc 1 n).filter P =
        ((Finset.range n).filter (fun k => Q k = true)).image (· + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hj1, hjn⟩, hPj⟩
        refine ⟨j - 1, ⟨by omega, ?_⟩, by omega⟩
        have h1 : j - 1 + 1 = j := by omega
        exact (hPQ (j - 1) (by omega)).mp (h1.symm ▸ hPj)
      · rintro ⟨k, ⟨hkn, hQk⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, (hPQ k hkn).mpr hQk⟩
    rw [himg, Finset.card_image_of_injective _ (fun x y h => by omega)]
    have hto : (Finset.range n).filter (fun k => Q k = true) =
        ((List.range n).filter Q).toFinset := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
        List.mem_range]
    rw [hto, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  rw [hcard_eq
        (fun j => 1 < OMA.S_oeis_a117069.a j ∧ ¬ (OMA.S_oeis_a117069.a j).Prime)
        (fun k =>
          let v := OMA.P_oeis_a117069_R1_H1.leading301.getD (k + 1) 0
          decide (1 < v) && !(OMA.P_oeis_a117069_R1_H1.isPrimeB v))
        (fun k hk => by
          have ha := OMA.P_oeis_a117069_R1_H1.a_eq_leading (j := k + 1) (by omega)
          have hlt := OMA.P_oeis_a117069_R1_H1.leading301_lt ⟨k + 1, by omega⟩ (by dsimp; omega)
          rw [ha]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          constructor
          · rintro ⟨h1, hnp⟩
            refine ⟨h1, ?_⟩
            cases hb : OMA.P_oeis_a117069_R1_H1.isPrimeB _
            · rfl
            · exact absurd ((OMA.P_oeis_a117069_R1_H1.isPrimeB_iff hlt).mp hb) hnp
          · rintro ⟨h1, hbf⟩
            exact ⟨h1, fun hp => by
              have := (OMA.P_oeis_a117069_R1_H1.isPrimeB_iff hlt).mpr hp
              rw [hbf] at this; exact Bool.false_ne_true this⟩),
      hcard_eq
        (fun j => (OMA.S_oeis_a117069.a j).Prime)
        (fun k => OMA.P_oeis_a117069_R1_H1.isPrimeB (OMA.P_oeis_a117069_R1_H1.leading301.getD (k + 1) 0))
        (fun k hk => by
          have ha := OMA.P_oeis_a117069_R1_H1.a_eq_leading (j := k + 1) (by omega)
          have hlt := OMA.P_oeis_a117069_R1_H1.leading301_lt ⟨k + 1, by omega⟩ (by dsimp; omega)
          rw [ha]
          exact (OMA.P_oeis_a117069_R1_H1.isPrimeB_iff hlt).symm)]
  exact OMA.P_oeis_a117069_R1_H1.leading301_counts_ok ⟨n, by omega⟩ hn0
