import OMAReductions.R_oeis_a351692_R1

-- Credit: @Lootheo
-- Exact finite classification of prime-pair exceptions through n = 200.
-- The prime table and bounded searches are verified by the Lean kernel.

namespace PrimePairCertificate
open OMA.S_oeis_a351692

private abbrev fastPrime (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n

private theorem count_step {a b i : ℕ} (hab : a ≤ b)
    (ha : Nat.count Nat.Prime a = i)
    (hg : Nat.count (fun k => fastPrime (a+k)) (b-a) = 1) :
    Nat.count Nat.Prime b = i+1 := by
  rw [show b = a+(b-a) by omega, Nat.count_add, ha]
  congr 1
  simpa only [Nat.prime_def_minFac] using hg

private def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]

private def primeAt (i : ℕ) : ℕ := primes[i]!

private theorem table_prime : ∀ i : Fin 400, fastPrime (primeAt i.val) := by
  decide +kernel

private theorem table_gaps : ∀ i : Fin 399,
    primeAt i.val < primeAt (i.val+1) ∧
    Nat.count (fun k => fastPrime (primeAt i.val+k)) (primeAt (i.val+1)-primeAt i.val) = 1 := by
  decide +kernel

private theorem table_count (i : ℕ) (hi : i < 400) : Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have hg := table_gaps ⟨i, by omega⟩
    exact count_step hg.1.le (ih (by omega)) hg.2

private theorem table_nth (i : ℕ) (hi : i < 400) : Nat.nth Nat.Prime i = primeAt i := by
  have h := Nat.nth_count (Nat.prime_def_minFac.mpr (table_prime ⟨i,hi⟩))
  simpa only [table_count i hi] using h

private abbrev candidate (n k : ℕ) : Prop :=
  1 ≤ k ∧ k < n ∧ fastPrime (primeAt (n-1) + 2*primeAt (n-k-1)) ∧
    fastPrime (primeAt (n-1) + 2*primeAt (n+k-1))

private theorem witness_iff (n k : ℕ) (hn : n ≤ 200) (hk : k < 200) :
    IsWitness n k ↔ candidate n k := by
  unfold IsWitness candidate
  by_cases hkn : k < n
  · have h1 : n-1 < 400 := by omega
    have h2 : n-k-1 < 400 := by omega
    have h3 : n+k-1 < 400 := by omega
    simp only [prime, table_nth _ h1, table_nth _ h2, table_nth _ h3,
      Nat.prime_def_minFac]
  · simp [hkn]

private abbrev exceptions : List ℕ := [1, 5, 7, 14, 16, 17, 18, 19, 33, 34, 43, 54, 77, 78, 80, 101, 127]

private theorem block_0 : ∀ i : Fin 25,
    let n := i.val + 0
    ((1 ≤ n ∧ ¬ ∃ k : Fin 200, candidate n k.val) ↔ n ∈ exceptions) := by
  decide +kernel

private theorem block_1 : ∀ i : Fin 25,
    let n := i.val + 25
    ((1 ≤ n ∧ ¬ ∃ k : Fin 200, candidate n k.val) ↔ n ∈ exceptions) := by
  decide +kernel

private theorem block_2 : ∀ i : Fin 25,
    let n := i.val + 50
    ((1 ≤ n ∧ ¬ ∃ k : Fin 200, candidate n k.val) ↔ n ∈ exceptions) := by
  decide +kernel

private theorem block_3 : ∀ i : Fin 25,
    let n := i.val + 75
    ((1 ≤ n ∧ ¬ ∃ k : Fin 200, candidate n k.val) ↔ n ∈ exceptions) := by
  decide +kernel

private theorem block_4 : ∀ i : Fin 25,
    let n := i.val + 100
    ((1 ≤ n ∧ ¬ ∃ k : Fin 200, candidate n k.val) ↔ n ∈ exceptions) := by
  decide +kernel

private theorem block_5 : ∀ i : Fin 25,
    let n := i.val + 125
    ((1 ≤ n ∧ ¬ ∃ k : Fin 200, candidate n k.val) ↔ n ∈ exceptions) := by
  decide +kernel

private theorem block_6 : ∀ i : Fin 25,
    let n := i.val + 150
    ((1 ≤ n ∧ ¬ ∃ k : Fin 200, candidate n k.val) ↔ n ∈ exceptions) := by
  decide +kernel

private theorem block_7 : ∀ i : Fin 25,
    let n := i.val + 175
    ((1 ≤ n ∧ ¬ ∃ k : Fin 200, candidate n k.val) ↔ n ∈ exceptions) := by
  decide +kernel

private theorem block_8 : ∀ i : Fin 1,
    let n := i.val + 200
    ((1 ≤ n ∧ ¬ ∃ k : Fin 200, candidate n k.val) ↔ n ∈ exceptions) := by
  decide +kernel

private theorem classified (n : ℕ) (hn : n ≤ 200) :
    ((1 ≤ n ∧ ¬ ∃ k : Fin 200, candidate n k.val) ↔ n ∈ exceptions) := by
  have hb : n / 25 ≤ 8 := by omega
  interval_cases he : n / 25
  · have h := block_0 ⟨n % 25, by omega⟩
    have hidx : n % 25 + 0 = n := by omega
    dsimp only at h
    simpa only [hidx] using h
  · have h := block_1 ⟨n % 25, by omega⟩
    have hidx : n % 25 + 25 = n := by omega
    dsimp only at h
    simpa only [hidx] using h
  · have h := block_2 ⟨n % 25, by omega⟩
    have hidx : n % 25 + 50 = n := by omega
    dsimp only at h
    simpa only [hidx] using h
  · have h := block_3 ⟨n % 25, by omega⟩
    have hidx : n % 25 + 75 = n := by omega
    dsimp only at h
    simpa only [hidx] using h
  · have h := block_4 ⟨n % 25, by omega⟩
    have hidx : n % 25 + 100 = n := by omega
    dsimp only at h
    simpa only [hidx] using h
  · have h := block_5 ⟨n % 25, by omega⟩
    have hidx : n % 25 + 125 = n := by omega
    dsimp only at h
    simpa only [hidx] using h
  · have h := block_6 ⟨n % 25, by omega⟩
    have hidx : n % 25 + 150 = n := by omega
    dsimp only at h
    simpa only [hidx] using h
  · have h := block_7 ⟨n % 25, by omega⟩
    have hidx : n % 25 + 175 = n := by omega
    dsimp only at h
    simpa only [hidx] using h
  · have h := block_8 ⟨n % 25, by omega⟩
    have hidx : n % 25 + 200 = n := by omega
    dsimp only at h
    simpa only [hidx] using h

end PrimePairCertificate

theorem OMA.solution : OMA.R_oeis_a351692_R1.H1 := by
  intro n hn
  have he : (∃ k, OMA.S_oeis_a351692.IsWitness n k) ↔
      ∃ k : Fin 200, PrimePairCertificate.candidate n k.val := by
    constructor
    · rintro ⟨k,hk⟩
      have hb : k < 200 := lt_of_lt_of_le hk.2.1 hn
      exact ⟨⟨k,hb⟩, (PrimePairCertificate.witness_iff n k hn hb).mp hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k.val, (PrimePairCertificate.witness_iff n k.val hn k.isLt).mpr hk⟩
  rw [he]
  simpa [PrimePairCertificate.exceptions, List.mem_cons, List.not_mem_nil,
    Set.mem_insert_iff, Set.mem_singleton_iff] using PrimePairCertificate.classified n hn
