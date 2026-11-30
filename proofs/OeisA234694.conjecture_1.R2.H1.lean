import OMAReductions.R_OeisA234694_conjecture_1_R2
import Mathlib

/-!
The first 272 primes are listed and matched against a trial-division walk through the integers.
For each n from 10 to 60 a value of k is tabulated for which the summand of the count equals 1;
the kernel checks the two primality conditions by trial division, reading the primes off the
list.
-/

namespace A234694Bounded

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this


private def walk : ℕ → ℕ → List ℕ → Bool
  | 0, _, l => l.isEmpty
  | fuel + 1, n, l =>
    if sieve n then
      match l with
      | [] => true
      | p :: t => p == n && walk fuel (n + 1) t
    else walk fuel (n + 1) l

private theorem walk_spec (fuel n : ℕ) (l : List ℕ) (h : walk fuel n l = true) (j : ℕ)
    (hj : j < l.length) : Nat.nth Nat.Prime (Nat.count Nat.Prime n + j) = l.getD j 0 := by
  induction fuel generalizing n l j with
  | zero =>
    simp only [walk, List.isEmpty_iff] at h
    subst h
    simp at hj
  | succ fuel ih =>
    unfold walk at h
    by_cases hs : sieve n = true
    · rw [if_pos hs] at h
      have hp : n.Prime := (sieve_spec n).mp hs
      cases l with
      | nil => simp at hj
      | cons p t =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, ht⟩ := h
        cases j with
        | zero => simpa using Nat.nth_count hp
        | succ i =>
          have := ih (p + 1) t ht i (by simpa using hj)
          rw [Nat.count_succ, if_pos hp] at this
          rw [show Nat.count Nat.Prime p + (i + 1) = Nat.count Nat.Prime p + 1 + i by omega, this]
          simp
    · rw [if_neg hs] at h
      have hp : ¬ n.Prime := fun hp => hs ((sieve_spec n).mpr hp)
      have := ih (n + 1) l h j hj
      rwa [Nat.count_succ, if_neg hp, Nat.add_zero] at this


private def plist : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
  809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
  937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747]

private theorem plist_len : plist.length = 272 := by decide +kernel

private theorem plist_walk : walk 1748 0 plist = true := by decide +kernel

private theorem nthp (j : ℕ) (hj : j < 272) : Nat.nth Nat.Prime j = plist.getD j 0 := by
  have := walk_spec _ 0 plist plist_walk j (by rw [plist_len]; exact hj)
  rwa [Nat.count_zero, Nat.zero_add] at this

/-- The value of `k` used for `n = 10, ..., 60` (the first ten entries are unused). -/
private def ws : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 2, 6, 10, 2, 4, 8, 6, 2, 12, 10, 12, 4, 8, 20, 4, 18, 2, 6, 2, 6, 10, 6, 8, 2, 24, 2, 14, 24, 8, 22, 28, 2, 20, 6, 12, 2, 8, 26, 6, 8, 20, 14, 2, 24, 18, 36, 12, 2, 18]

private theorem table : ∀ n : ℕ, n < 61 → 9 < n →
    1 ≤ ws.getD n 0 ∧ ws.getD n 0 < n ∧
    1 ≤ ws.getD n 0 + plist.getD (n - ws.getD n 0 - 1) 0 ∧
    ws.getD n 0 + plist.getD (n - ws.getD n 0 - 1) 0 - 1 < 272 ∧
    sieve (ws.getD n 0 + plist.getD (n - ws.getD n 0 - 1) 0) = true ∧
    sieve (plist.getD (ws.getD n 0 + plist.getD (n - ws.getD n 0 - 1) 0 - 1) 0 -
      (ws.getD n 0 + plist.getD (n - ws.getD n 0 - 1) 0) + 1) = true := by
  decide +kernel

end A234694Bounded

theorem OMA.solution : OMA.R_OeisA234694_conjecture_1_R2.H1 := by
  intro n lo hi
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := A234694Bounded.table n (by omega) lo
  have e1 : Nat.nth Nat.Prime (n - A234694Bounded.ws.getD n 0 - 1) =
      A234694Bounded.plist.getD (n - A234694Bounded.ws.getD n 0 - 1) 0 :=
    A234694Bounded.nthp _ (by omega)
  unfold OeisA234694.a
  apply Finset.sum_pos'
  · intro i _
    exact Nat.zero_le _
  · refine ⟨A234694Bounded.ws.getD n 0, Finset.mem_Ico.mpr ⟨h1, h2⟩, ?_⟩
    dsimp only
    rw [e1, A234694Bounded.nthp _ h4, if_pos ⟨(A234694Bounded.sieve_spec _).mp h5,
      (A234694Bounded.sieve_spec _).mp h6⟩]
    exact Nat.one_pos
