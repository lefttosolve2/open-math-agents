import OMAReductions.R_oeis_a210642_R1_H1_R1

-- Step oeis-a210642.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a210642.R1.H1.R1
-- Credit: @walterreade

namespace A210642H1

private def factModUp (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | s + 1, k, acc => factModUp m s (Nat.add k 1) (Nat.mod (Nat.mul acc (Nat.add k 1)) m)

private lemma factModUp_eq (m : ℕ) :
    ∀ s k acc, acc = k.factorial % m → factModUp m s k acc = (k + s).factorial % m
  | 0, k, acc, h => by simpa [factModUp] using h
  | s + 1, k, acc, h => by
    dsimp only [factModUp]
    have hstep : Nat.mod (Nat.mul acc (Nat.add k 1)) m = (k + 1).factorial % m := by
      change (acc * (k + 1)) % m = (k + 1).factorial % m
      rw [h, Nat.mod_mul_mod, Nat.factorial_succ, Nat.mul_comm]
    have ih := factModUp_eq m s (k + 1) (Nat.mod (Nat.mul acc (Nat.add k 1)) m) hstep
    have hk : k + 1 + s = k + (s + 1) := by omega
    simpa only [Nat.add_eq, hk] using ih

private def checkNe (m t : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | s + 1, k, acc =>
    match Nat.beq acc t with
    | true => false
    | false => checkNe m t s (Nat.add k 1) (Nat.mod (Nat.mul acc (Nat.add k 1)) m)

private lemma checkNe_sound (m t : ℕ) :
    ∀ s k acc, acc = k.factorial % m → checkNe m t s k acc = true →
      ∀ j, k ≤ j → j < k + s → j.factorial % m ≠ t
  | 0, _, _, _, _, _, h1, h2 => by omega
  | s + 1, k, acc, hacc, h, j, hj1, hj2 => by
    dsimp only [checkNe] at h
    cases heq : Nat.beq acc t <;> rw [heq] at h
    · dsimp only at h
      by_cases hjk : j = k
      · subst hjk
        intro hc
        rw [hacc, hc] at heq
        simp at heq
      · have hstep : Nat.mod (Nat.mul acc (Nat.add k 1)) m = (k + 1).factorial % m := by
          change (acc * (k + 1)) % m = (k + 1).factorial % m
          rw [hacc, Nat.mod_mul_mod, Nat.factorial_succ, Nat.mul_comm]
        exact checkNe_sound m t s (k + 1) (Nat.mod (Nat.mul acc (Nat.add k 1)) m) hstep
          (by simpa only [Nat.add_eq] using h) j (by omega) (by omega)
    · dsimp only at h; exact Bool.noConfusion h

private def checkOne (n m : ℕ) : Bool :=
  match Nat.ble 2 m with
  | false => false
  | true =>
    match Nat.ble (Nat.add m 1) (Nat.mul 2 n) with
    | false => false
    | true =>
      let t := factModUp m n 0 (Nat.mod 1 m)
      checkNe m t (Nat.sub n 1) 1 (Nat.mod 1 m)

private lemma checkOne_sound {n m : ℕ} (hn : 1 ≤ n) (h : checkOne n m = true) :
    1 < m ∧ m < 2 * n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m]) := by
  dsimp only [checkOne] at h
  cases h1 : Nat.ble 2 m <;> rw [h1] at h
  · dsimp only at h; exact Bool.noConfusion h
  · dsimp only at h
    cases h2 : Nat.ble (Nat.add m 1) (Nat.mul 2 n) <;> rw [h2] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      have hm1 : 1 < m := by have := Nat.le_of_ble_eq_true h1; omega
      have hmlt : m < 2 * n := by
        have := Nat.le_of_ble_eq_true h2; simp only [Nat.add_eq, Nat.mul_eq] at this; omega
      have ht : factModUp m n 0 (Nat.mod 1 m) = n.factorial % m := by
        simpa using factModUp_eq m n 0 (Nat.mod 1 m) rfl
      refine ⟨hm1, hmlt, ?_⟩
      intro k hk1 hk2 hmod
      have hne := checkNe_sound m (factModUp m n 0 (Nat.mod 1 m)) (n - 1) 1 (Nat.mod 1 m) rfl
        (by simpa only [Nat.sub_eq] using h) k (by omega) (by omega)
      rw [ht] at hne
      exact hne hmod

private def checkRow (n : ℕ) : List ℕ → Bool
  | [] => true
  | m :: rest =>
    match checkOne n m with
    | false => false
    | true => checkRow (Nat.add n 2) rest

private lemma checkRow_sound :
    ∀ (L : List ℕ) (n : ℕ), 2 ≤ n → Even n → checkRow n L = true →
      ∀ j, n ≤ j → j < n + 2 * L.length → Even j →
        ∃ m : ℕ, 1 < m ∧ m < 2 * j ∧ ∀ k : ℕ, 0 < k → k < j → ¬ (k.factorial ≡ j.factorial [MOD m])
  | [], _, _, _, _, _, h1, h2, _ => by simp at h2; omega
  | m :: rest, n, hn, hev, h, j, hj1, hj2, hjev => by
    dsimp only [checkRow] at h
    cases ho : checkOne n m <;> rw [ho] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      by_cases hjn : j = n
      · subst hjn
        exact ⟨m, checkOne_sound (by omega) ho⟩
      · obtain ⟨a, ha⟩ := hev
        obtain ⟨b, hb⟩ := hjev
        simp only [List.length_cons] at hj2
        exact checkRow_sound rest (n + 2) (by omega) ⟨a + 1, by omega⟩
          (by simpa only [Nat.add_eq] using h) j (by omega) (by omega) ⟨b, hb⟩

private def checkBlocks (n : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => true
  | (cnt, L) :: rest =>
    match Nat.beq L.length cnt with
    | false => false
    | true =>
      match checkRow n L with
      | false => false
      | true => checkBlocks (Nat.add n (Nat.mul 2 cnt)) rest

private lemma checkBlocks_sound :
    ∀ (B : List (ℕ × List ℕ)) (n tot : ℕ),
      2 ≤ n → Even n → (B.map (fun b => b.1)).sum = tot →
      checkBlocks n B = true →
      ∀ j, n ≤ j → j < n + 2 * tot → Even j →
        ∃ m : ℕ, 1 < m ∧ m < 2 * j ∧ ∀ k : ℕ, 0 < k → k < j → ¬ (k.factorial ≡ j.factorial [MOD m])
  | [], n, tot, _, _, htot, _, j, h1, h2, _ => by
    simp only [List.map_nil, List.sum_nil] at htot; omega
  | (cnt, L) :: rest, n, tot, hn, hev, htot, h, j, h1, h2, hjev => by
    dsimp only [checkBlocks] at h
    cases hlen : Nat.beq L.length cnt <;> rw [hlen] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      cases hrow : checkRow n L <;> rw [hrow] at h
      · dsimp only at h; exact Bool.noConfusion h
      · dsimp only at h
        have hL : L.length = cnt := Nat.eq_of_beq_eq_true hlen
        simp only [List.map_cons, List.sum_cons] at htot
        by_cases hj : j < n + 2 * cnt
        · exact checkRow_sound L n hn hev hrow j h1 (by omega) hjev
        · obtain ⟨a, ha⟩ := hev
          exact checkBlocks_sound rest (n + 2 * cnt) (tot - cnt) (by omega) ⟨a + cnt, by omega⟩
            (by omega) (by simpa only [Nat.add_eq, Nat.mul_eq] using h) j (by omega) (by omega) hjev

private def witnessBlocks : List (ℕ × List ℕ) := [
  (25, [13, 19, 23, 23, 29, 29, 37, 43, 47, 47, 53, 53, 61, 67, 71, 71, 79, 83, 79, 89, 83, 89, 103, 107, 109]),
  (25, [113, 113, 113, 127, 127, 113, 139, 131, 139, 151, 139, 151, 163, 167, 167, 173, 163, 181, 151, 191, 193, 193, 199, 193, 211]),
  (25, [199, 211, 199, 227, 229, 229, 233, 239, 233, 239, 251, 257, 263, 241, 271, 271, 269, 283, 283, 283, 293, 283, 293, 307, 311]),
  (25, [313, 317, 317, 317, 317, 317, 331, 337, 347, 347, 353, 353, 353, 367, 367, 373, 373, 383, 379, 389, 389, 397, 397, 401, 397]),
  (25, [409, 419, 401, 409, 431, 431, 439, 439, 431, 439, 443, 457, 463, 461, 457, 467, 463, 479, 487, 491, 491, 499, 503, 503, 503]),
  (25, [509, 509, 521, 523, 523, 523, 521, 509, 523, 541, 547, 557, 563, 563, 569, 571, 577, 577, 587, 577, 593, 599, 601, 601, 601]),
  (25, [613, 619, 619, 619, 619, 617, 631, 643, 647, 647, 647, 659, 661, 661, 661, 661, 677, 677, 683, 683, 691, 659, 691, 701, 709]),
  (25, [701, 719, 709, 727, 727, 709, 739, 743, 743, 751, 751, 757, 761, 761, 769, 769, 751, 769, 787, 761, 773, 787, 797, 787, 809]),
  (25, [811, 809, 821, 827, 829, 829, 829, 839, 823, 839, 853, 859, 863, 863, 863, 863, 877, 883, 887, 881, 881, 883, 887, 887, 907]),
  (25, [911, 907, 911, 911, 929, 919, 937, 937, 941, 947, 953, 947, 953, 967, 967, 971, 977, 983, 983, 983, 983, 997, 997, 997, 1009]),
  (25, [1013, 1019, 1013, 1019, 1031, 1021, 1033, 1039, 1039, 1049, 1051, 1031, 1061, 1031, 1069, 1069, 1069, 1061, 1087, 1087, 1087, 1097, 1103, 1097, 1103]),
  (25, [1103, 1117, 1117, 1123, 1129, 1109, 1117, 1129, 1129, 1151, 1153, 1153, 1163, 1163, 1171, 1153, 1163, 1181, 1163, 1181, 1193, 1193, 1193, 1201, 1201]),
  (25, [1213, 1213, 1217, 1171, 1231, 1231, 1237, 1229, 1237, 1237, 1249, 1259, 1249, 1259, 1249, 1259, 1259, 1283, 1279, 1291, 1291, 1297, 1301, 1303, 1303]),
  (25, [1277, 1307, 1307, 1321, 1327, 1327, 1327, 1327, 1327, 1327, 1327, 1327, 1361, 1367, 1367, 1361, 1373, 1373, 1373, 1381, 1381, 1381, 1381, 1399, 1409]),
  (25, [1373, 1399, 1423, 1423, 1427, 1433, 1433, 1439, 1439, 1439, 1451, 1459, 1459, 1459, 1451, 1471, 1471, 1483, 1487, 1481, 1489, 1499, 1499, 1499, 1493]),
  (25, [1493, 1511, 1523, 1523, 1523, 1531, 1531, 1543, 1531, 1543, 1549, 1553, 1559, 1559, 1571, 1567, 1579, 1571, 1567, 1583, 1583, 1583, 1601, 1601, 1607]),
  (25, [1613, 1613, 1621, 1627, 1627, 1627, 1637, 1637, 1627, 1637, 1637, 1637, 1657, 1663, 1669, 1669, 1669, 1669, 1667, 1669, 1693, 1699, 1697, 1699, 1709]),
  (25, [1697, 1699, 1723, 1709, 1723, 1723, 1733, 1733, 1747, 1747, 1753, 1759, 1759, 1759, 1753, 1759, 1777, 1783, 1787, 1789, 1787, 1789, 1787, 1801, 1811]),
  (25, [1811, 1811, 1823, 1823, 1823, 1831, 1831, 1831, 1847, 1847, 1847, 1831, 1823, 1867, 1871, 1873, 1877, 1879, 1877, 1877, 1889, 1879, 1879, 1907, 1907]),
  (25, [1901, 1913, 1913, 1913, 1889, 1933, 1933, 1931, 1913, 1949, 1949, 1931, 1951, 1951, 1949, 1951, 1951, 1979, 1987, 1987, 1993, 1999, 1999, 1997, 2003]),
  (9, [2011, 2017, 2017, 2017, 2029, 2029, 2039, 2039, 2039])
]

private lemma witnessBlocks_sum : (witnessBlocks.map (fun b => b.1)).sum = 509 := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma witnessBlocks_ok : checkBlocks 8 witnessBlocks = true := rfl

theorem solve : OMA.R_oeis_a210642_R1_H1_R1.H1 := by
  intro n hn1 hn2 hev
  obtain ⟨k, hk⟩ := hev
  exact checkBlocks_sound witnessBlocks 8 509 (by omega) ⟨4, by omega⟩
    witnessBlocks_sum witnessBlocks_ok n (by omega) (by omega) ⟨k, hk⟩

end A210642H1

theorem OMA.solution : OMA.R_oeis_a210642_R1_H1_R1.H1 := A210642H1.solve
