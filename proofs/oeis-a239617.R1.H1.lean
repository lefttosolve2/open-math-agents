import OMAReductions.R_oeis_a239617_R1
import Mathlib

/-!
# Proof of oeis-a239617.R1.H1

Verifies for every `4 < n ≤ 3000` an explicit prime `p` from a 25-element table
(each certified with `pi(2*p) - pi(p)` prime via a 320-prime kernel table and
`Nat.primeCounting`/`Nat.count`) such that `2*n - p` is prime (`decide +kernel`,
zero `native_decide`).
-/

namespace OEIS_A239617_H1

open OMA.S_oeis_a239617

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else if n < (d + 2) * (d + 2) then true
    else if n % (d + 2) = 0 then false
    else noDiv6 n (d + 6) fuel

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt1 hdvd1 hlt2 hdvd2
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro k hdk hk6 hk2 hdkn
      rcases eq_or_lt_of_le hdk with rfl | hkgt
      · exact hdvd1 (Nat.mod_eq_zero_of_dvd hdkn)
      · have hkge : d + 2 ≤ k := by omega
        have hkge' : (d + 2) * (d + 2) ≤ k * k := Nat.mul_le_mul hkge hkge
        omega
    · intro k hdk hk6 hk2 hdkn
      rcases eq_or_lt_of_le hdk with rfl | hkgt
      · exact hdvd1 (Nat.mod_eq_zero_of_dvd hdkn)
      · have hkge : d + 2 ≤ k := by omega
        rcases eq_or_lt_of_le hkge with heq | hkgt2
        · rw [← heq] at hdkn
          exact hdvd2 (Nat.mod_eq_zero_of_dvd hdkn)
        · have hkge6 : d + 6 ≤ k := by omega
          exact ih (d + 6) (by omega) (by omega) h k hkge6 hk6 hk2 hdkn

private theorem noDiv6_complete_aux (n d fuel : ℕ) (hp : n.Prime) (hn5 : 5 ≤ n)
    (hd : 5 ≤ d) (hd6 : d % 6 = 5) (hdn : d ≤ n) (hfuel : n < d + 6 * fuel) :
    noDiv6 n d fuel = true := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    unfold noDiv6
    split_ifs with hlt1 hdvd1 hlt2 hdvd2
    · rfl
    · exfalso
      have hdvdn : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd1
      rcases hp.eq_one_or_self_of_dvd d hdvdn with hd1 | hdn_eq
      · omega
      · rw [hdn_eq] at hlt1; nlinarith
    · rfl
    · exfalso
      have hdvdn : (d + 2) ∣ n := Nat.dvd_of_mod_eq_zero hdvd2
      rcases hp.eq_one_or_self_of_dvd (d + 2) hdvdn with hd1 | hdn_eq
      · omega
      · rw [hdn_eq] at hlt2; nlinarith
    · have hdsq2 : (d + 2) * (d + 2) ≤ n := by omega
      have hdn' : d + 6 ≤ n := by nlinarith
      exact ih (d + 6) (by omega) (by omega) hdn' (by omega)

private def isPrimeSmall (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 n)

private theorem isPrimeSmall_iff (n : ℕ) : isPrimeSmall n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeSmall, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
    · exact Nat.prime_two
    · exact Nat.prime_three
    · by_contra hnp
      have hm := Nat.minFac_prime (by omega : n ≠ 1)
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hm_n2 : n.minFac % 2 ≠ 0 := by
        intro h; have := Nat.dvd_of_mod_eq_zero h
        rcases hm.eq_one_or_self_of_dvd 2 this with h1 | h2; omega
        have := h2 ▸ hm_dvd; omega
      have hm_n3 : n.minFac % 3 ≠ 0 := by
        intro h; have := Nat.dvd_of_mod_eq_zero h
        rcases hm.eq_one_or_self_of_dvd 3 this with h1 | h3; omega
        have := h3 ▸ hm_dvd; omega
      have hm5 : 5 ≤ n.minFac := by have := hm.two_le; omega
      have hm6 : n.minFac % 6 = 1 ∨ n.minFac % 6 = 5 := by omega
      exact noDiv6_sound n 5 n (by omega) (by omega) hnd n.minFac hm5 hm6 (by nlinarith) hm_dvd
  · intro hp
    simp only [isPrimeSmall, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    rcases eq_or_ne n 2 with rfl | hn2
    · left; left; rfl
    · rcases eq_or_ne n 3 with rfl | hn3
      · left; right; rfl
      · right
        have hnd2 : ¬ 2 ∣ n := fun h => by rcases hp.eq_one_or_self_of_dvd 2 h with _ | _ <;> omega
        have hnd3 : ¬ 3 ∣ n := fun h => by rcases hp.eq_one_or_self_of_dvd 3 h with _ | _ <;> omega
        have hn_m2 : n % 2 = 1 := by have h := mt Nat.dvd_of_mod_eq_zero hnd2; omega
        have hn_m3 : n % 3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnd3
        have hn5 : 5 ≤ n := by have := hp.two_le; omega
        exact ⟨⟨⟨hn5, hn_m2⟩, hn_m3⟩, noDiv6_complete_aux n 5 n hp hn5 (by omega) (by omega) hn5 (by omega)⟩

private def primeTbl : List (List ℕ) := [
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131],
  [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311],
  [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503],
  [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719],
  [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941],
  [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163],
  [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423],
  [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619],
  [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877],
  [1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129]
]

private def getPrime (i : ℕ) : ℕ := (primeTbl.getD (i / 32) []).getD (i % 32) 0

private def allCompBetween (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun j => !(isPrimeSmall (lo + j))

private theorem allCompBetween_spec (lo hi : ℕ) (h : allCompBetween lo hi = true) :
    ∀ x, lo ≤ x → x < hi → ¬ x.Prime := by
  intro x hlo hhi hxp
  simp only [allCompBetween, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have hx := h (x - lo) (by omega)
  rw [show lo + (x - lo) = x by omega] at hx
  have ht := (isPrimeSmall_iff x).mpr hxp
  rw [ht] at hx
  cases hx

private theorem count_eq_of_no_primes (lo hi : ℕ) (hle : lo ≤ hi)
    (hno : ∀ x, lo ≤ x → x < hi → ¬ x.Prime) :
    Nat.count Nat.Prime hi = Nat.count Nat.Prime lo := by
  induction hi, hle using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [Nat.count_succ, if_neg (hno k hk (Nat.lt_succ_self k)), Nat.add_zero]
    exact ih (fun x h1 h2 => hno x h1 (Nat.lt_succ_of_lt h2))

private def checkPrimesRow (r : ℕ) : Bool :=
  (List.range 32).all fun off =>
    if 320 ≤ r * 32 + off then true
    else
      let lo := if r * 32 + off = 0 then 0 else getPrime (r * 32 + off - 1) + 1
      let p := getPrime (r * 32 + off)
      decide (lo ≤ p) && allCompBetween lo p && isPrimeSmall p

private def checkPrimesBlock (r0 len : ℕ) : Bool :=
  (List.range len).all fun dr => checkPrimesRow (r0 + dr)

private theorem checkPrimes_0 : checkPrimesBlock 0 5 = true := by decide +kernel
private theorem checkPrimes_1 : checkPrimesBlock 5 5 = true := by decide +kernel

private theorem checkPrimesRow_ok : ∀ r < 10, checkPrimesRow r = true := by
  intro r hr
  have hdisj : r < 5 ∨ 5 ≤ r := by omega
  rcases hdisj with h0 | h1
  · have hc := checkPrimes_0
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 0 + (r - 0) = r by omega] using hc (r - 0) (by omega)
  · have hc := checkPrimes_1
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 5 + (r - 5) = r by omega] using hc (r - 5) (by omega)

private theorem checkPrimes_spec :
    ∀ k < 320, getPrime k = Nat.nth Nat.Prime k ∧ Nat.count Nat.Prime (getPrime k + 1) = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    have hrow := checkPrimesRow_ok 0 (by omega)
    simp only [checkPrimesRow, List.all_eq_true, List.mem_range] at hrow
    have hitem := hrow 0 (by omega)
    rw [if_neg (by omega), if_pos rfl] at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    rcases hitem with ⟨⟨hle, hcomp⟩, hpBool⟩
    have hp : (getPrime 0).Prime := (isPrimeSmall_iff _).mp hpBool
    have hcnt : Nat.count Nat.Prime (getPrime 0) = 0 := by
      rw [count_eq_of_no_primes 0 (getPrime 0) hle (allCompBetween_spec 0 _ hcomp)]
      exact @Nat.count_zero Nat.Prime _
    have hnth : Nat.nth Nat.Prime 0 = getPrime 0 := by
      have := Nat.nth_count hp; rwa [hcnt] at this
    refine ⟨hnth.symm, ?_⟩
    rw [Nat.count_succ, if_pos hp, hcnt]
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    have hrow := checkPrimesRow_ok ((k + 1) / 32) (by omega)
    simp only [checkPrimesRow, List.all_eq_true, List.mem_range] at hrow
    have hitem := hrow ((k + 1) % 32) (by omega)
    rw [show (k + 1) / 32 * 32 + (k + 1) % 32 = k + 1 by omega,
      if_neg (by omega : ¬ 320 ≤ k + 1),
      if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel] at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    rcases hitem with ⟨⟨hle, hcomp⟩, hpBool⟩
    have hp : (getPrime (k + 1)).Prime := (isPrimeSmall_iff _).mp hpBool
    have hcnt : Nat.count Nat.Prime (getPrime (k + 1)) = k + 1 := by
      rw [count_eq_of_no_primes (getPrime k + 1) (getPrime (k + 1)) hle (allCompBetween_spec _ _ hcomp), ihk.2]
    have hnth : Nat.nth Nat.Prime (k + 1) = getPrime (k + 1) := by
      have := Nat.nth_count hp; rwa [hcnt] at this
    refine ⟨hnth.symm, ?_⟩
    rw [Nat.count_succ, if_pos hp, hcnt]

private theorem primeCounting_interval {j x : ℕ} (hj : j + 1 < 320)
    (hlo : getPrime j ≤ x) (hhi : x < getPrime (j + 1)) :
    Nat.primeCounting x = j + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting']
  have hrow := checkPrimesRow_ok ((j + 1) / 32) (by omega)
  simp only [checkPrimesRow, List.all_eq_true, List.mem_range] at hrow
  have hitem := hrow ((j + 1) % 32) (by omega)
  rw [show (j + 1) / 32 * 32 + (j + 1) % 32 = j + 1 by omega,
    if_neg (by omega : ¬ 320 ≤ j + 1),
    if_neg (by omega : j + 1 ≠ 0), Nat.add_sub_cancel] at hitem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
  rcases hitem with ⟨⟨_, hcomp⟩, _⟩
  have hno : ∀ y, getPrime j + 1 ≤ y → y < x + 1 → ¬ y.Prime :=
    fun y hy1 hy2 => allCompBetween_spec _ _ hcomp y hy1 (by omega)
  rw [count_eq_of_no_primes (getPrime j + 1) (x + 1) (by omega) hno]
  exact (checkPrimes_spec j (by omega)).2

private def pTable : List (ℕ × ℕ × ℕ) := [(7, 3, 5), (11, 4, 7), (13, 5, 8), (23, 8, 13), (31, 10, 17), (53, 15, 26), (59, 16, 29), (67, 18, 31), (73, 20, 33), (97, 24, 43), (103, 26, 45), (107, 27, 46), (127, 30, 53), (131, 31, 54), (251, 53, 94), (263, 55, 98), (379, 74, 133), (383, 75, 134), (409, 79, 140), (443, 85, 152), (449, 86, 153), (463, 89, 156), (491, 93, 164), (499, 94, 167), (1009, 168, 305)]

private def checkPEntry (e : ℕ × ℕ × ℕ) : Bool :=
  let p := e.1; let ip := e.2.1; let j2 := e.2.2
  decide (ip < 319) && decide (j2 < 319) &&
    decide (getPrime ip = p) &&
    decide (getPrime j2 ≤ 2 * p) && decide (2 * p < getPrime (j2 + 1)) &&
    isPrimeSmall p && isPrimeSmall (j2 - ip)

private theorem checkPTable_ok : pTable.all checkPEntry = true := by decide +kernel

private def checkWit (n pi : ℕ) : Bool :=
  let p := (pTable.getD pi (0, 0, 0)).1
  decide (pi < pTable.length) && decide (p < 2 * n) && isPrimeSmall (2 * n - p)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | pi :: rest => checkWit start pi && checkBlk (start + 1) rest

private theorem checkBlk_sound (start : ℕ) (pis : List ℕ) (h : checkBlk start pis = true) :
    ∀ i (hi : i < pis.length), checkWit (start + i) pis[i] = true := by
  induction pis generalizing start with
  | nil => intro i hi; simp at hi
  | cons pi rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n pi : ℕ} (h : checkWit n pi = true) : 0 < a n := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hpi, hlt⟩, hq⟩
  have hmem : pTable.getD pi (0, 0, 0) ∈ pTable := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi, Option.getD_some]
    exact List.getElem_mem hpi
  have hpe := List.all_eq_true.mp checkPTable_ok _ hmem
  simp only [checkPEntry, Bool.and_eq_true, decide_eq_true_eq] at hpe
  rcases hpe with ⟨⟨⟨⟨⟨⟨hip, hj2⟩, hgp⟩, hlo⟩, hhi⟩, hpBool⟩, hdiff⟩
  let p := (pTable.getD pi (0, 0, 0)).1
  let q := 2 * n - p
  have hpi1 : Nat.primeCounting p = (pTable.getD pi (0, 0, 0)).2.1 + 1 := by
    dsimp only [p]; rw [← hgp, Nat.primeCounting, Nat.primeCounting']
    exact (checkPrimes_spec _ (by omega)).2
  have hpi2 : Nat.primeCounting (2 * p) = (pTable.getD pi (0, 0, 0)).2.2 + 1 := by
    dsimp only [p]; exact primeCounting_interval (by omega) hlo hhi
  have hp_mem : (p, q) ∈ {t : ℕ × ℕ | P n t.1 t.2} := by
    refine ⟨by change p + (2 * n - p) = 2 * n; omega,
      (isPrimeSmall_iff _).mp hpBool, (isPrimeSmall_iff _).mp hq, ?_⟩
    change (Nat.primeCounting (2 * p) - Nat.primeCounting p).Prime
    rw [hpi2, hpi1, show (pTable.getD pi (0, 0, 0)).2.2 + 1 - ((pTable.getD pi (0, 0, 0)).2.1 + 1) =
        (pTable.getD pi (0, 0, 0)).2.2 - (pTable.getD pi (0, 0, 0)).2.1 by omega]
    exact (isPrimeSmall_iff _).mp hdiff
  have hfin : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    refine ((Set.finite_Icc 0 (2 * n)).prod (Set.finite_Icc 0 (2 * n))).subset ?_
    rintro ⟨a1, a2⟩ ⟨hsum, _⟩
    simp only [Set.mem_prod, Set.mem_Icc]; dsimp only at hsum ⊢
    refine ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩
  exact (Set.ncard_pos hfin).mpr ⟨_, hp_mem⟩

private def wC_0 : List ℕ := [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1]
private theorem checkC_0 : checkBlk 5 wC_0 = true := by decide +kernel
private def wC_1 : List ℕ := [1, 0, 3, 0, 0, 1, 0, 2, 1, 0, 4, 1, 0, 0, 1, 1]
private theorem checkC_1 : checkBlk 21 wC_1 = true := by decide +kernel
private def wC_2 : List ℕ := [0, 3, 0, 0, 1, 1, 0, 6, 0, 2, 1, 0, 4, 1, 2, 0]
private theorem checkC_2 : checkBlk 37 wC_2 = true := by decide +kernel
private def wC_3 : List ℕ := [3, 0, 0, 1, 0, 0, 1, 0, 2, 1, 2, 4, 3, 3, 0, 3]
private theorem checkC_3 : checkBlk 53 wC_3 = true := by decide +kernel
private def wC_4 : List ℕ := [0, 2, 1, 0, 0, 1, 1, 2, 3, 0, 0, 1, 1, 0, 6, 1]
private theorem checkC_4 : checkBlk 69 wC_4 = true := by decide +kernel
private def wC_5 : List ℕ := [0, 3, 0, 2, 1, 0, 4, 1, 0, 0, 1, 1, 2, 3, 0, 0]
private theorem checkC_5 : checkBlk 85 wC_5 = true := by decide +kernel
private def wC_6 : List ℕ := [1, 0, 0, 1, 1, 2, 3, 3, 0, 3, 1, 2, 6, 4, 0, 6]
private theorem checkC_6 : checkBlk 101 wC_6 = true := by decide +kernel
private def wC_7 : List ℕ := [0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 2, 3, 0, 4, 1, 0]
private theorem checkC_7 : checkBlk 117 wC_7 = true := by decide +kernel
private def wC_8 : List ℕ := [7, 1, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 0, 1, 1, 2]
private theorem checkC_8 : checkBlk 133 wC_8 = true := by decide +kernel
private def wC_9 : List ℕ := [6, 0, 4, 1, 2, 4, 6, 4, 0, 3, 0, 0, 1, 0, 2, 1]
private theorem checkC_9 : checkBlk 149 wC_9 = true := by decide +kernel
private def wC_10 : List ℕ := [2, 10, 3, 3, 0, 3, 1, 0, 5, 1, 2, 6, 0, 0, 1, 0]
private theorem checkC_10 : checkBlk 165 wC_10 = true := by decide +kernel
private def wC_11 : List ℕ := [2, 1, 0, 4, 1, 2, 0, 3, 1, 0, 3, 1, 0, 11, 0, 2]
private theorem checkC_11 : checkBlk 181 wC_11 = true := by decide +kernel
private def wC_12 : List ℕ := [1, 0, 4, 1, 2, 0, 3, 0, 2, 1, 2, 0, 6, 1, 2, 3]
private theorem checkC_12 : checkBlk 197 wC_12 = true := by decide +kernel
private def wC_13 : List ℕ := [0, 0, 1, 1, 2, 5, 0, 0, 1, 1, 0, 6, 0, 2, 1, 0]
private theorem checkC_13 : checkBlk 213 wC_13 = true := by decide +kernel
private def wC_14 : List ℕ := [12, 1, 2, 0, 3, 0, 0, 1, 0, 2, 1, 2, 10, 3, 0, 4]
private theorem checkC_14 : checkBlk 229 wC_14 = true := by decide +kernel
private def wC_15 : List ℕ := [1, 2, 0, 5, 0, 2, 1, 2, 0, 6, 0, 2, 1, 0, 4, 1]
private theorem checkC_15 : checkBlk 245 wC_15 = true := by decide +kernel
private def wC_16 : List ℕ := [2, 7, 3, 0, 0, 1, 1, 2, 6, 4, 10, 3, 3, 0, 6, 1]
private theorem checkC_16 : checkBlk 261 wC_16 = true := by decide +kernel
private def wC_17 : List ℕ := [0, 5, 1, 2, 5, 0, 7, 1, 0, 4, 1, 0, 0, 1, 1, 0]
private theorem checkC_17 : checkBlk 277 wC_17 = true := by decide +kernel
private def wC_18 : List ℕ := [3, 1, 2, 3, 0, 8, 1, 0, 4, 1, 0, 0, 1, 1, 0, 3]
private theorem checkC_18 : checkBlk 293 wC_18 = true := by decide +kernel
private def wC_19 : List ℕ := [1, 0, 3, 0, 0, 1, 1, 2, 13, 3, 0, 3, 1, 2, 5, 0]
private theorem checkC_19 : checkBlk 309 wC_19 = true := by decide +kernel
private def wC_20 : List ℕ := [0, 1, 0, 2, 1, 0, 4, 1, 0, 0, 1, 1, 2, 3, 4, 0]
private theorem checkC_20 : checkBlk 325 wC_20 = true := by decide +kernel
private def wC_21 : List ℕ := [3, 0, 2, 1, 0, 4, 1, 2, 0, 3, 1, 2, 3, 0, 7, 1]
private theorem checkC_21 : checkBlk 341 wC_21 = true := by decide +kernel
private def wC_22 : List ℕ := [2, 0, 6, 1, 2, 3, 0, 7, 1, 2, 0, 5, 1, 0, 3, 1]
private theorem checkC_22 : checkBlk 357 wC_22 = true := by decide +kernel
private def wC_23 : List ℕ := [0, 11, 0, 2, 1, 2, 0, 6, 1, 0, 3, 0, 2, 1, 2, 0]
private theorem checkC_23 : checkBlk 373 wC_23 = true := by decide +kernel
private def wC_24 : List ℕ := [6, 0, 2, 1, 2, 4, 11, 3, 0, 3, 1, 2, 6, 0, 7, 1]
private theorem checkC_24 : checkBlk 389 wC_24 = true := by decide +kernel
private def wC_25 : List ℕ := [2, 8, 5, 0, 0, 1, 1, 2, 5, 0, 0, 1, 0, 0, 1, 1]
private theorem checkC_25 : checkBlk 405 wC_25 = true := by decide +kernel
private def wC_26 : List ℕ := [2, 3, 0, 9, 1, 2, 4, 6, 4, 0, 3, 0, 0, 1, 0, 2]
private theorem checkC_26 : checkBlk 421 wC_26 = true := by decide +kernel
private def wC_27 : List ℕ := [1, 2, 7, 3, 3, 0, 3, 0, 0, 1, 0, 2, 1, 2, 8, 3]
private theorem checkC_27 : checkBlk 437 wC_27 = true := by decide +kernel
private def wC_28 : List ℕ := [3, 4, 3, 4, 0, 5, 0, 2, 1, 2, 0, 11, 1, 2, 3, 0]
private theorem checkC_28 : checkBlk 453 wC_28 = true := by decide +kernel
private def wC_29 : List ℕ := [4, 1, 2, 0, 6, 0, 2, 1, 0, 8, 1, 0, 10, 1, 2, 4]
private theorem checkC_29 : checkBlk 469 wC_29 = true := by decide +kernel
private def wC_30 : List ℕ := [3, 4, 0, 3, 0, 2, 1, 0, 7, 1, 0, 8, 1, 2, 0, 3]
private theorem checkC_30 : checkBlk 485 wC_30 = true := by decide +kernel
private def wC_31 : List ℕ := [1, 0, 3, 1, 2, 6, 3, 0, 11, 0, 2, 1, 0, 0, 1, 1]
private theorem checkC_31 : checkBlk 501 wC_31 = true := by decide +kernel
private def wC_32 : List ℕ := [2, 3, 0, 0, 1, 1, 0, 11, 1, 2, 3, 0, 0, 1, 1, 2]
private theorem checkC_32 : checkBlk 517 wC_32 = true := by decide +kernel
private def wC_33 : List ℕ := [5, 0, 0, 1, 1, 0, 6, 1, 2, 3, 3, 7, 6, 3, 0, 19]
private theorem checkC_33 : checkBlk 533 wC_33 = true := by decide +kernel
private def wC_34 : List ℕ := [0, 0, 1, 0, 2, 1, 0, 8, 1, 0, 4, 1, 2, 0, 3, 1]
private theorem checkC_34 : checkBlk 549 wC_34 = true := by decide +kernel
private def wC_35 : List ℕ := [0, 3, 1, 0, 11, 1, 2, 5, 3, 4, 5, 3, 4, 5, 0, 0]
private theorem checkC_35 : checkBlk 565 wC_35 = true := by decide +kernel
private def wC_36 : List ℕ := [1, 1, 2, 6, 0, 10, 1, 2, 0, 13, 1, 2, 3, 0, 7, 1]
private theorem checkC_36 : checkBlk 581 wC_36 = true := by decide +kernel
private def wC_37 : List ℕ := [0, 7, 1, 0, 4, 1, 2, 0, 3, 1, 2, 3, 4, 0, 6, 0]
private theorem checkC_37 : checkBlk 597 wC_37 = true := by decide +kernel
private def wC_38 : List ℕ := [2, 1, 0, 4, 1, 0, 0, 1, 1, 0, 3, 1, 2, 3, 3, 0]
private theorem checkC_38 : checkBlk 613 wC_38 = true := by decide +kernel
private def wC_39 : List ℕ := [11, 1, 2, 19, 0, 4, 1, 2, 8, 5, 9, 4, 3, 0, 0, 1]
private theorem checkC_39 : checkBlk 629 wC_39 = true := by decide +kernel
private def wC_40 : List ℕ := [0, 2, 1, 0, 0, 1, 1, 0, 3, 0, 0, 1, 0, 2, 1, 2]
private theorem checkC_40 : checkBlk 645 wC_40 = true := by decide +kernel
private def wC_41 : List ℕ := [4, 3, 0, 0, 1, 1, 0, 5, 1, 2, 3, 3, 7, 6, 3, 4]
private theorem checkC_41 : checkBlk 661 wC_41 = true := by decide +kernel
private def wC_42 : List ℕ := [5, 5, 4, 5, 6, 7, 6, 0, 7, 1, 0, 8, 1, 0, 10, 1]
private theorem checkC_42 : checkBlk 677 wC_42 = true := by decide +kernel
private def wC_43 : List ℕ := [2, 0, 3, 1, 2, 3, 4, 8, 14, 3, 0, 11, 1, 2, 5, 0]
private theorem checkC_43 : checkBlk 693 wC_43 = true := by decide +kernel
private def wC_44 : List ℕ := [9, 1, 2, 9, 5, 7, 0, 3, 0, 0, 1, 0, 2, 1, 0, 7]
private theorem checkC_44 : checkBlk 709 wC_44 = true := by decide +kernel
private def wC_45 : List ℕ := [1, 2, 0, 3, 0, 0, 1, 1, 0, 6, 1, 2, 3, 3, 0, 5]
private theorem checkC_45 : checkBlk 725 wC_45 = true := by decide +kernel
private def wC_46 : List ℕ := [1, 2, 5, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 12, 1, 2]
private theorem checkC_46 : checkBlk 741 wC_46 = true := by decide +kernel
private def wC_47 : List ℕ := [4, 3, 0, 4, 1, 2, 7, 14, 0, 8, 1, 2, 0, 5, 1, 2]
private theorem checkC_47 : checkBlk 757 wC_47 = true := by decide +kernel
private def wC_48 : List ℕ := [3, 6, 0, 5, 1, 0, 6, 0, 2, 1, 0, 9, 1, 2, 0, 3]
private theorem checkC_48 : checkBlk 773 wC_48 = true := by decide +kernel
private def wC_49 : List ℕ := [0, 2, 1, 2, 0, 11, 0, 2, 1, 2, 4, 11, 3, 0, 3, 0]
private theorem checkC_49 : checkBlk 789 wC_49 = true := by decide +kernel
private def wC_50 : List ℕ := [2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 0, 3, 1, 2]
private theorem checkC_50 : checkBlk 805 wC_50 = true := by decide +kernel
private def wC_51 : List ℕ := [3, 0, 7, 1, 2, 4, 5, 6, 4, 3, 5, 0, 5, 1, 0, 5]
private theorem checkC_51 : checkBlk 821 wC_51 = true := by decide +kernel
private def wC_52 : List ℕ := [0, 0, 1, 1, 2, 13, 3, 4, 3, 3, 4, 6, 4, 0, 13, 0]
private theorem checkC_52 : checkBlk 837 wC_52 = true := by decide +kernel
private def wC_53 : List ℕ := [0, 1, 1, 2, 11, 0, 9, 1, 2, 4, 6, 0, 0, 1, 1, 2]
private theorem checkC_53 : checkBlk 853 wC_53 = true := by decide +kernel
private def wC_54 : List ℕ := [13, 0, 8, 1, 2, 0, 5, 1, 0, 3, 1, 0, 5, 1, 0, 6]
private theorem checkC_54 : checkBlk 869 wC_54 = true := by decide +kernel
private def wC_55 : List ℕ := [1, 2, 5, 3, 4, 6, 3, 0, 5, 1, 0, 6, 0, 0, 1, 1]
private theorem checkC_55 : checkBlk 885 wC_55 = true := by decide +kernel
private def wC_56 : List ℕ := [2, 11, 3, 0, 3, 1, 2, 11, 0, 4, 1, 2, 7, 11, 0, 4]
private theorem checkC_56 : checkBlk 901 wC_56 = true := by decide +kernel
private def wC_57 : List ℕ := [1, 2, 0, 5, 1, 2, 3, 6, 7, 13, 0, 7, 1, 2, 4, 5]
private theorem checkC_57 : checkBlk 917 wC_57 = true := by decide +kernel
private def wC_58 : List ℕ := [11, 0, 3, 1, 0, 5, 0, 0, 1, 0, 0, 1, 1, 2, 3, 0]
private theorem checkC_58 : checkBlk 933 wC_58 = true := by decide +kernel
private def wC_59 : List ℕ := [4, 1, 2, 4, 6, 0, 4, 1, 0, 12, 1, 0, 16, 1, 2, 7]
private theorem checkC_59 : checkBlk 949 wC_59 = true := by decide +kernel
private def wC_60 : List ℕ := [3, 4, 7, 3, 0, 0, 1, 1, 2, 6, 8, 8, 3, 0, 0, 1]
private theorem checkC_60 : checkBlk 965 wC_60 = true := by decide +kernel
private def wC_61 : List ℕ := [1, 2, 5, 7, 9, 3, 3, 9, 11, 0, 4, 1, 0, 12, 1, 2]
private theorem checkC_61 : checkBlk 981 wC_61 = true := by decide +kernel
private def wC_62 : List ℕ := [0, 3, 1, 0, 3, 0, 0, 1, 0, 2, 1, 2, 0, 3, 1, 0]
private theorem checkC_62 : checkBlk 997 wC_62 = true := by decide +kernel
private def wC_63 : List ℕ := [3, 1, 2, 5, 0, 0, 1, 1, 2, 13, 0, 4, 1, 2, 7, 5]
private theorem checkC_63 : checkBlk 1013 wC_63 = true := by decide +kernel
private def wC_64 : List ℕ := [4, 0, 3, 1, 2, 20, 0, 8, 1, 0, 7, 1, 2, 4, 3, 0]
private theorem checkC_64 : checkBlk 1029 wC_64 = true := by decide +kernel
private def wC_65 : List ℕ := [0, 1, 0, 0, 1, 1, 2, 3, 0, 9, 1, 2, 4, 5, 0, 0]
private theorem checkC_65 : checkBlk 1045 wC_65 = true := by decide +kernel
private def wC_66 : List ℕ := [1, 1, 2, 6, 4, 10, 3, 0, 0, 1, 1, 0, 6, 0, 0, 1]
private theorem checkC_66 : checkBlk 1061 wC_66 = true := by decide +kernel
private def wC_67 : List ℕ := [1, 2, 6, 0, 4, 1, 2, 0, 6, 1, 2, 3, 7, 7, 5, 3]
private theorem checkC_67 : checkBlk 1077 wC_67 = true := by decide +kernel
private def wC_68 : List ℕ := [0, 6, 1, 2, 5, 5, 7, 6, 3, 7, 5, 7, 0, 6, 0, 2]
private theorem checkC_68 : checkBlk 1093 wC_68 = true := by decide +kernel
private def wC_69 : List ℕ := [1, 0, 21, 1, 2, 0, 3, 1, 2, 3, 4, 9, 13, 0, 0, 1]
private theorem checkC_69 : checkBlk 1109 wC_69 = true := by decide +kernel
private def wC_70 : List ℕ := [0, 2, 1, 2, 0, 3, 1, 2, 3, 4, 4, 6, 0, 0, 1, 0]
private theorem checkC_70 : checkBlk 1125 wC_70 = true := by decide +kernel
private def wC_71 : List ℕ := [2, 1, 2, 0, 3, 1, 0, 3, 1, 0, 6, 0, 2, 1, 2, 4]
private theorem checkC_71 : checkBlk 1141 wC_71 = true := by decide +kernel
private def wC_72 : List ℕ := [11, 0, 0, 1, 1, 2, 5, 4, 12, 3, 3, 7, 13, 0, 4, 1]
private theorem checkC_72 : checkBlk 1157 wC_72 = true := by decide +kernel
private def wC_73 : List ℕ := [0, 0, 1, 1, 0, 3, 0, 2, 1, 0, 8, 1, 2, 4, 3, 7]
private theorem checkC_73 : checkBlk 1173 wC_73 = true := by decide +kernel
private def wC_74 : List ℕ := [0, 3, 1, 0, 5, 0, 0, 1, 1, 0, 6, 0, 2, 1, 0, 4]
private theorem checkC_74 : checkBlk 1189 wC_74 = true := by decide +kernel
private def wC_75 : List ℕ := [1, 2, 4, 3, 0, 4, 1, 0, 18, 1, 0, 16, 1, 2, 7, 3]
private theorem checkC_75 : checkBlk 1205 wC_75 = true := by decide +kernel
private def wC_76 : List ℕ := [4, 0, 3, 0, 2, 1, 0, 7, 1, 2, 8, 3, 0, 4, 1, 2]
private theorem checkC_76 : checkBlk 1221 wC_76 = true := by decide +kernel
private def wC_77 : List ℕ := [0, 5, 1, 0, 3, 0, 2, 1, 2, 10, 5, 3, 4, 3, 10, 4]
private theorem checkC_77 : checkBlk 1237 wC_77 = true := by decide +kernel
private def wC_78 : List ℕ := [6, 4, 0, 5, 1, 2, 6, 5, 16, 11, 3, 0, 5, 1, 2, 6]
private theorem checkC_78 : checkBlk 1253 wC_78 = true := by decide +kernel
private def wC_79 : List ℕ := [0, 7, 1, 2, 0, 11, 0, 2, 1, 0, 0, 1, 1, 0, 3, 1]
private theorem checkC_79 : checkBlk 1269 wC_79 = true := by decide +kernel
private def wC_80 : List ℕ := [2, 3, 3, 8, 13, 3, 4, 5, 0, 4, 1, 2, 8, 5, 0, 0]
private theorem checkC_80 : checkBlk 1285 wC_80 = true := by decide +kernel
private def wC_81 : List ℕ := [1, 1, 2, 6, 4, 8, 3, 0, 7, 1, 2, 0, 17, 0, 2, 1]
private theorem checkC_81 : checkBlk 1301 wC_81 = true := by decide +kernel
private def wC_82 : List ℕ := [2, 9, 6, 0, 10, 1, 2, 4, 6, 4, 0, 3, 1, 2, 5, 0]
private theorem checkC_82 : checkBlk 1317 wC_82 = true := by decide +kernel
private def wC_83 : List ℕ := [0, 1, 0, 2, 1, 2, 0, 3, 1, 0, 3, 1, 0, 6, 0, 0]
private theorem checkC_83 : checkBlk 1333 wC_83 = true := by decide +kernel
private def wC_84 : List ℕ := [1, 0, 2, 1, 0, 4, 1, 2, 0, 3, 0, 0, 1, 1, 0, 11]
private theorem checkC_84 : checkBlk 1349 wC_84 = true := by decide +kernel
private def wC_85 : List ℕ := [1, 2, 3, 0, 0, 1, 1, 2, 5, 0, 4, 1, 2, 0, 6, 0]
private theorem checkC_85 : checkBlk 1365 wC_85 = true := by decide +kernel
private def wC_86 : List ℕ := [2, 1, 2, 9, 6, 3, 0, 3, 1, 2, 5, 0, 7, 1, 2, 8]
private theorem checkC_86 : checkBlk 1381 wC_86 = true := by decide +kernel
private def wC_87 : List ℕ := [5, 0, 0, 1, 1, 0, 5, 0, 0, 1, 1, 2, 11, 3, 4, 3]
private theorem checkC_87 : checkBlk 1397 wC_87 = true := by decide +kernel
private def wC_88 : List ℕ := [0, 4, 1, 2, 4, 6, 9, 0, 3, 0, 2, 1, 0, 10, 1, 2]
private theorem checkC_88 : checkBlk 1413 wC_88 = true := by decide +kernel
private def wC_89 : List ℕ := [0, 3, 1, 0, 3, 0, 2, 1, 2, 8, 6, 3, 4, 3, 0, 4]
private theorem checkC_89 : checkBlk 1429 wC_89 = true := by decide +kernel
private def wC_90 : List ℕ := [1, 2, 0, 5, 1, 2, 3, 0, 8, 1, 0, 18, 1, 0, 4, 1]
private theorem checkC_90 : checkBlk 1445 wC_90 = true := by decide +kernel
private def wC_91 : List ℕ := [2, 0, 3, 1, 2, 3, 0, 10, 1, 2, 24, 11, 0, 4, 1, 2]
private theorem checkC_91 : checkBlk 1461 wC_91 = true := by decide +kernel
private def wC_92 : List ℕ := [7, 5, 4, 0, 3, 0, 2, 1, 0, 16, 1, 0, 0, 1, 1, 2]
private theorem checkC_92 : checkBlk 1477 wC_92 = true := by decide +kernel
private def wC_93 : List ℕ := [3, 4, 8, 3, 3, 16, 6, 4, 4, 11, 0, 0, 1, 1, 2, 5]
private theorem checkC_93 : checkBlk 1493 wC_93 = true := by decide +kernel
private def wC_94 : List ℕ := [0, 7, 1, 2, 0, 6, 0, 2, 1, 2, 7, 13, 3, 0, 3, 0]
private theorem checkC_94 : checkBlk 1509 wC_94 = true := by decide +kernel
private def wC_95 : List ℕ := [2, 1, 2, 0, 6, 1, 2, 3, 7, 0, 6, 1, 0, 5, 1, 2]
private theorem checkC_95 : checkBlk 1525 wC_95 = true := by decide +kernel
private def wC_96 : List ℕ := [6, 3, 0, 13, 0, 2, 1, 0, 4, 1, 2, 7, 3, 6, 4, 3]
private theorem checkC_96 : checkBlk 1541 wC_96 = true := by decide +kernel
private def wC_97 : List ℕ := [4, 0, 11, 1, 2, 17, 0, 0, 1, 1, 2, 5, 6, 4, 3, 0]
private theorem checkC_97 : checkBlk 1557 wC_97 = true := by decide +kernel
private def wC_98 : List ℕ := [7, 1, 2, 4, 13, 7, 9, 3, 5, 9, 15, 4, 0, 5, 0, 0]
private theorem checkC_98 : checkBlk 1573 wC_98 = true := by decide +kernel
private def wC_99 : List ℕ := [1, 1, 2, 17, 3, 0, 3, 1, 0, 6, 0, 2, 1, 2, 9, 14]
private theorem checkC_99 : checkBlk 1589 wC_99 = true := by decide +kernel
private def wC_100 : List ℕ := [0, 4, 1, 0, 4, 1, 2, 0, 3, 0, 2, 1, 2, 0, 20, 1]
private theorem checkC_100 : checkBlk 1605 wC_100 = true := by decide +kernel
private def wC_101 : List ℕ := [2, 3, 6, 4, 6, 3, 7, 5, 0, 0, 1, 0, 0, 1, 1, 2]
private theorem checkC_101 : checkBlk 1621 wC_101 = true := by decide +kernel
private def wC_102 : List ℕ := [3, 3, 0, 3, 1, 2, 15, 4, 4, 14, 3, 7, 11, 9, 4, 5]
private theorem checkC_102 : checkBlk 1637 wC_102 = true := by decide +kernel
private def wC_103 : List ℕ := [0, 0, 1, 1, 0, 6, 1, 0, 3, 1, 0, 11, 0, 2, 1, 0]
private theorem checkC_103 : checkBlk 1653 wC_103 = true := by decide +kernel
private def wC_104 : List ℕ := [0, 1, 1, 2, 3, 9, 0, 3, 0, 2, 1, 2, 4, 11, 0, 0]
private theorem checkC_104 : checkBlk 1669 wC_104 = true := by decide +kernel
private def wC_105 : List ℕ := [1, 1, 2, 5, 0, 0, 1, 1, 2, 6, 4, 4, 3, 0, 0, 1]
private theorem checkC_105 : checkBlk 1685 wC_105 = true := by decide +kernel
private def wC_106 : List ℕ := [1, 2, 6, 11, 7, 3, 0, 8, 1, 0, 4, 1, 2, 7, 3, 6]
private theorem checkC_106 : checkBlk 1701 wC_106 = true := by decide +kernel
private def wC_107 : List ℕ := [8, 3, 4, 0, 5, 1, 2, 6, 6, 23, 11, 0, 7, 1, 2, 0]
private theorem checkC_107 : checkBlk 1717 wC_107 = true := by decide +kernel
private def wC_108 : List ℕ := [5, 0, 0, 1, 0, 0, 1, 1, 2, 3, 3, 4, 3, 3, 4, 11]
private theorem checkC_108 : checkBlk 1733 wC_108 = true := by decide +kernel
private def wC_109 : List ℕ := [0, 4, 1, 2, 0, 6, 1, 2, 3, 5, 0, 5, 1, 0, 6, 1]
private theorem checkC_109 : checkBlk 1749 wC_109 = true := by decide +kernel
private def wC_110 : List ℕ := [2, 19, 0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 0, 3, 1, 2]
private theorem checkC_110 : checkBlk 1765 wC_110 = true := by decide +kernel
private def wC_111 : List ℕ := [3, 0, 0, 1, 1, 2, 11, 6, 0, 3, 1, 2, 5, 0, 0, 1]
private theorem checkC_111 : checkBlk 1781 wC_111 = true := by decide +kernel
private def wC_112 : List ℕ := [1, 2, 6, 0, 4, 1, 2, 7, 5, 4, 0, 3, 1, 0, 13, 0]
private theorem checkC_112 : checkBlk 1797 wC_112 = true := by decide +kernel
private def wC_113 : List ℕ := [2, 1, 0, 8, 1, 2, 0, 3, 1, 0, 3, 1, 0, 6, 1, 2]
private theorem checkC_113 : checkBlk 1813 wC_113 = true := by decide +kernel
private def wC_114 : List ℕ := [13, 3, 4, 11, 0, 4, 1, 2, 4, 5, 0, 0, 1, 0, 2, 1]
private theorem checkC_114 : checkBlk 1829 wC_114 = true := by decide +kernel
private def wC_115 : List ℕ := [2, 16, 3, 3, 0, 3, 1, 0, 17, 0, 2, 1, 2, 0, 6, 1]
private theorem checkC_115 : checkBlk 1845 wC_115 = true := by decide +kernel
private def wC_116 : List ℕ := [2, 3, 0, 4, 1, 2, 0, 6, 1, 0, 3, 1, 0, 13, 1, 2]
private theorem checkC_116 : checkBlk 1861 wC_116 = true := by decide +kernel
private def wC_117 : List ℕ := [5, 3, 4, 6, 3, 4, 11, 0, 4, 1, 0, 0, 1, 1, 2, 3]
private theorem checkC_117 : checkBlk 1877 wC_117 = true := by decide +kernel
private def wC_118 : List ℕ := [0, 9, 1, 2, 7, 15, 4, 0, 3, 0, 2, 1, 0, 8, 1, 2]
private theorem checkC_118 : checkBlk 1893 wC_118 = true := by decide +kernel
private def wC_119 : List ℕ := [12, 3, 5, 4, 3, 0, 0, 1, 1, 2, 6, 0, 8, 1, 2, 16]
private theorem checkC_119 : checkBlk 1909 wC_119 = true := by decide +kernel
private def wC_120 : List ℕ := [5, 4, 0, 3, 0, 0, 1, 1, 2, 11, 0, 10, 1, 2, 4, 6]
private theorem checkC_120 : checkBlk 1925 wC_120 = true := by decide +kernel
private def wC_121 : List ℕ := [4, 0, 3, 0, 2, 1, 2, 0, 13, 1, 2, 3, 5, 4, 6, 3]
private theorem checkC_121 : checkBlk 1941 wC_121 = true := by decide +kernel
private def wC_122 : List ℕ := [0, 5, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 2]
private theorem checkC_122 : checkBlk 1957 wC_122 = true := by decide +kernel
private def wC_123 : List ℕ := [3, 4, 0, 3, 0, 2, 1, 2, 4, 5, 3, 18, 3, 5, 0, 5]
private theorem checkC_123 : checkBlk 1973 wC_123 = true := by decide +kernel
private def wC_124 : List ℕ := [1, 2, 5, 5, 7, 6, 3, 8, 13, 0, 4, 1, 2, 8, 6, 0]
private theorem checkC_124 : checkBlk 1989 wC_124 = true := by decide +kernel
private def wC_125 : List ℕ := [0, 1, 0, 2, 1, 0, 10, 1, 0, 0, 1, 1, 0, 3, 1, 2]
private theorem checkC_125 : checkBlk 2005 wC_125 = true := by decide +kernel
private def wC_126 : List ℕ := [3, 3, 10, 6, 3, 4, 5, 0, 0, 1, 1, 0, 5, 1, 2, 3]
private theorem checkC_126 : checkBlk 2021 wC_126 = true := by decide +kernel
private def wC_127 : List ℕ := [3, 8, 6, 0, 4, 1, 0, 4, 1, 2, 7, 3, 0, 0, 1, 1]
private theorem checkC_127 : checkBlk 2037 wC_127 = true := by decide +kernel
private def wC_128 : List ℕ := [0, 6, 1, 2, 3, 3, 0, 11, 1, 2, 5, 11, 4, 5, 0, 0]
private theorem checkC_128 : checkBlk 2053 wC_128 = true := by decide +kernel
private def wC_129 : List ℕ := [1, 0, 2, 1, 0, 9, 1, 2, 9, 3, 4, 0, 3, 0, 0, 1]
private theorem checkC_129 : checkBlk 2069 wC_129 = true := by decide +kernel
private def wC_130 : List ℕ := [1, 2, 14, 3, 7, 3, 3, 0, 5, 1, 2, 5, 7, 7, 6, 3]
private theorem checkC_130 : checkBlk 2085 wC_130 = true := by decide +kernel
private def wC_131 : List ℕ := [8, 13, 5, 0, 5, 1, 2, 6, 0, 7, 1, 0, 0, 1, 1, 2]
private theorem checkC_131 : checkBlk 2101 wC_131 = true := by decide +kernel
private def wC_132 : List ℕ := [3, 0, 0, 1, 1, 2, 11, 0, 0, 1, 1, 2, 13, 0, 4, 1]
private theorem checkC_132 : checkBlk 2117 wC_132 = true := by decide +kernel
private def wC_133 : List ℕ := [0, 0, 1, 1, 2, 3, 0, 0, 1, 1, 2, 6, 0, 4, 1, 0]
private theorem checkC_133 : checkBlk 2133 wC_133 = true := by decide +kernel
private def wC_134 : List ℕ := [7, 1, 2, 0, 3, 1, 2, 3, 4, 8, 6, 3, 10, 5, 5, 4]
private theorem checkC_134 : checkBlk 2149 wC_134 = true := by decide +kernel
private def wC_135 : List ℕ := [6, 6, 0, 5, 1, 2, 5, 0, 0, 1, 1, 2, 15, 0, 4, 1]
private theorem checkC_135 : checkBlk 2165 wC_135 = true := by decide +kernel
private def wC_136 : List ℕ := [2, 0, 11, 1, 0, 3, 1, 2, 11, 0, 16, 1, 2, 4, 5, 5]
private theorem checkC_136 : checkBlk 2181 wC_136 = true := by decide +kernel
private def wC_137 : List ℕ := [4, 3, 0, 8, 1, 0, 7, 1, 2, 8, 3, 0, 23, 1, 2, 7]
private theorem checkC_137 : checkBlk 2197 wC_137 = true := by decide +kernel
private def wC_138 : List ℕ := [5, 0, 0, 1, 1, 2, 20, 4, 10, 3, 3, 0, 5, 1, 0, 6]
private theorem checkC_138 : checkBlk 2213 wC_138 = true := by decide +kernel
private def wC_139 : List ℕ := [0, 2, 1, 0, 10, 1, 0, 4, 1, 2, 4, 3, 4, 12, 3, 0]
private theorem checkC_139 : checkBlk 2229 wC_139 = true := by decide +kernel
private def wC_140 : List ℕ := [0, 1, 1, 2, 11, 0, 18, 1, 2, 7, 5, 4, 0, 3, 1, 0]
private theorem checkC_140 : checkBlk 2245 wC_140 = true := by decide +kernel
private def wC_141 : List ℕ := [6, 0, 0, 1, 0, 2, 1, 2, 4, 3, 3, 4, 3, 4, 4, 6]
private theorem checkC_141 : checkBlk 2261 wC_141 = true := by decide +kernel
private def wC_142 : List ℕ := [0, 0, 1, 1, 2, 11, 5, 0, 3, 1, 0, 5, 1, 2, 6, 3]
private theorem checkC_142 : checkBlk 2277 wC_142 = true := by decide +kernel
private def wC_143 : List ℕ := [7, 11, 0, 4, 1, 2, 0, 5, 1, 0, 3, 1, 0, 13, 1, 2]
private theorem checkC_143 : checkBlk 2293 wC_143 = true := by decide +kernel
private def wC_144 : List ℕ := [22, 3, 4, 11, 3, 0, 11, 1, 2, 5, 13, 8, 6, 0, 0, 1]
private theorem checkC_144 : checkBlk 2309 wC_144 = true := by decide +kernel
private def wC_145 : List ℕ := [0, 2, 1, 0, 0, 1, 1, 0, 3, 1, 0, 3, 1, 2, 13, 0]
private theorem checkC_145 : checkBlk 2325 wC_145 = true := by decide +kernel
private def wC_146 : List ℕ := [4, 1, 0, 4, 1, 2, 4, 3, 0, 9, 1, 2, 7, 6, 0, 8]
private theorem checkC_146 : checkBlk 2341 wC_146 = true := by decide +kernel
private def wC_147 : List ℕ := [1, 2, 7, 15, 4, 7, 3, 0, 0, 1, 1, 0, 6, 0, 2, 1]
private theorem checkC_147 : checkBlk 2357 wC_147 = true := by decide +kernel
private def wC_148 : List ℕ := [2, 9, 6, 3, 4, 3, 0, 4, 1, 2, 0, 13, 1, 2, 3, 5]
private theorem checkC_148 : checkBlk 2373 wC_148 = true := by decide +kernel
private def wC_149 : List ℕ := [12, 6, 3, 12, 5, 6, 0, 6, 0, 0, 1, 0, 2, 1, 0, 0]
private theorem checkC_149 : checkBlk 2389 wC_149 = true := by decide +kernel
private def wC_150 : List ℕ := [1, 1, 2, 3, 4, 0, 3, 0, 2, 1, 2, 4, 13, 3, 0, 3]
private theorem checkC_150 : checkBlk 2405 wC_150 = true := by decide +kernel
private def wC_151 : List ℕ := [1, 2, 5, 4, 7, 5, 3, 7, 6, 6, 4, 13, 5, 0, 5, 1]
private theorem checkC_151 : checkBlk 2421 wC_151 = true := by decide +kernel
private def wC_152 : List ℕ := [2, 6, 0, 7, 1, 0, 8, 1, 2, 4, 3, 0, 7, 1, 2, 8]
private theorem checkC_152 : checkBlk 2437 wC_152 = true := by decide +kernel
private def wC_153 : List ℕ := [11, 4, 0, 3, 1, 0, 13, 1, 2, 5, 0, 7, 1, 2, 4, 6]
private theorem checkC_153 : checkBlk 2453 wC_153 = true := by decide +kernel
private def wC_154 : List ℕ := [0, 0, 1, 0, 2, 1, 0, 24, 1, 2, 0, 3, 1, 0, 3, 1]
private theorem checkC_154 : checkBlk 2469 wC_154 = true := by decide +kernel
private def wC_155 : List ℕ := [2, 5, 0, 0, 1, 0, 2, 1, 2, 4, 3, 3, 0, 3, 1, 0]
private theorem checkC_155 : checkBlk 2485 wC_155 = true := by decide +kernel
private def wC_156 : List ℕ := [6, 1, 0, 13, 0, 2, 1, 0, 0, 1, 1, 2, 3, 0, 0, 1]
private theorem checkC_156 : checkBlk 2501 wC_156 = true := by decide +kernel
private def wC_157 : List ℕ := [1, 2, 11, 4, 4, 3, 0, 9, 1, 2, 4, 5, 0, 7, 1, 2]
private theorem checkC_157 : checkBlk 2517 wC_157 = true := by decide +kernel
private def wC_158 : List ℕ := [0, 6, 1, 2, 3, 5, 7, 6, 3, 0, 17, 0, 2, 1, 0, 8]
private theorem checkC_158 : checkBlk 2533 wC_158 = true := by decide +kernel
private def wC_159 : List ℕ := [1, 2, 10, 3, 0, 0, 1, 1, 0, 11, 1, 0, 3, 1, 0, 11]
private theorem checkC_159 : checkBlk 2549 wC_159 = true := by decide +kernel
private def wC_160 : List ℕ := [1, 2, 5, 3, 4, 5, 3, 4, 6, 7, 4, 5, 0, 9, 1, 0]
private theorem checkC_160 : checkBlk 2565 wC_160 = true := by decide +kernel
private def wC_161 : List ℕ := [10, 1, 2, 7, 3, 5, 0, 3, 0, 2, 1, 2, 0, 11, 1, 2]
private theorem checkC_161 : checkBlk 2581 wC_161 = true := by decide +kernel
private def wC_162 : List ℕ := [3, 0, 4, 1, 2, 0, 5, 1, 2, 3, 7, 0, 13, 1, 2, 5]
private theorem checkC_162 : checkBlk 2597 wC_162 = true := by decide +kernel
private def wC_163 : List ℕ := [6, 4, 6, 3, 0, 15, 0, 0, 1, 0, 2, 1, 2, 8, 3, 3]
private theorem checkC_163 : checkBlk 2613 wC_163 = true := by decide +kernel
private def wC_164 : List ℕ := [4, 3, 4, 4, 15, 0, 8, 1, 2, 7, 11, 0, 8, 1, 0, 0]
private theorem checkC_164 : checkBlk 2629 wC_164 = true := by decide +kernel
private def wC_165 : List ℕ := [1, 1, 2, 3, 7, 7, 3, 0, 8, 1, 0, 4, 1, 0, 18, 1]
private theorem checkC_165 : checkBlk 2645 wC_165 = true := by decide +kernel
private def wC_166 : List ℕ := [2, 9, 3, 4, 0, 3, 1, 2, 6, 0, 18, 1, 2, 7, 5, 8]
private theorem checkC_166 : checkBlk 2661 wC_166 = true := by decide +kernel
private def wC_167 : List ℕ := [0, 3, 0, 2, 1, 2, 16, 6, 3, 16, 3, 5, 4, 11, 4, 10]
private theorem checkC_167 : checkBlk 2677 wC_167 = true := by decide +kernel
private def wC_168 : List ℕ := [5, 0, 7, 1, 0, 8, 1, 0, 16, 1, 0, 12, 1, 2, 0, 3]
private theorem checkC_168 : checkBlk 2693 wC_168 = true := by decide +kernel
private def wC_169 : List ℕ := [1, 0, 3, 0, 0, 1, 1, 2, 5, 3, 0, 3, 1, 0, 5, 0]
private theorem checkC_169 : checkBlk 2709 wC_169 = true := by decide +kernel
private def wC_170 : List ℕ := [0, 1, 1, 0, 6, 1, 2, 3, 3, 4, 5, 3, 4, 6, 0, 4]
private theorem checkC_170 : checkBlk 2725 wC_170 = true := by decide +kernel
private def wC_171 : List ℕ := [1, 0, 0, 1, 0, 2, 1, 2, 7, 3, 3, 7, 3, 0, 0, 1]
private theorem checkC_171 : checkBlk 2741 wC_171 = true := by decide +kernel
private def wC_172 : List ℕ := [0, 2, 1, 2, 8, 3, 0, 0, 1, 1, 0, 5, 0, 2, 1, 2]
private theorem checkC_172 : checkBlk 2757 wC_172 = true := by decide +kernel
private def wC_173 : List ℕ := [7, 11, 3, 4, 3, 5, 4, 5, 4, 0, 6, 1, 0, 5, 1, 0]
private theorem checkC_173 : checkBlk 2773 wC_173 = true := by decide +kernel
private def wC_174 : List ℕ := [6, 0, 2, 1, 2, 0, 6, 1, 2, 3, 0, 4, 1, 2, 10, 11]
private theorem checkC_174 : checkBlk 2789 wC_174 = true := by decide +kernel
private def wC_175 : List ℕ := [5, 4, 3, 5, 9, 17, 4, 7, 5, 6, 0, 6, 1, 2, 11, 6]
private theorem checkC_175 : checkBlk 2805 wC_175 = true := by decide +kernel
private def wC_176 : List ℕ := [8, 5, 0, 0, 1, 1, 0, 15, 0, 0, 1, 0, 0, 1, 1, 2]
private theorem checkC_176 : checkBlk 2821 wC_176 = true := by decide +kernel
private def wC_177 : List ℕ := [3, 0, 4, 1, 2, 4, 17, 4, 0, 3, 1, 0, 6, 0, 2, 1]
private theorem checkC_177 : checkBlk 2837 wC_177 = true := by decide +kernel
private def wC_178 : List ℕ := [2, 0, 5, 1, 2, 3, 0, 4, 1, 0, 7, 1, 2, 4, 3, 5]
private theorem checkC_178 : checkBlk 2853 wC_178 = true := by decide +kernel
private def wC_179 : List ℕ := [9, 3, 4, 0, 5, 0, 0, 1, 1, 0, 11, 1, 2, 3, 3, 4]
private theorem checkC_179 : checkBlk 2869 wC_179 = true := by decide +kernel
private def wC_180 : List ℕ := [5, 3, 4, 6, 7, 4, 13, 7, 0, 13, 0, 2, 1, 2, 0, 6]
private theorem checkC_180 : checkBlk 2885 wC_180 = true := by decide +kernel
private def wC_181 : List ℕ := [1, 2, 3, 0, 4, 1, 0, 7, 1, 0, 4, 1, 2, 0, 3, 1]
private theorem checkC_181 : checkBlk 2901 wC_181 = true := by decide +kernel
private def wC_182 : List ℕ := [0, 3, 1, 2, 6, 3, 0, 11, 0, 2, 1, 0, 0, 1, 1, 0]
private theorem checkC_182 : checkBlk 2917 wC_182 = true := by decide +kernel
private def wC_183 : List ℕ := [3, 0, 2, 1, 0, 0, 1, 1, 2, 3, 0, 0, 1, 1, 2, 5]
private theorem checkC_183 : checkBlk 2933 wC_183 = true := by decide +kernel
private def wC_184 : List ℕ := [4, 4, 3, 0, 7, 1, 0, 4, 1, 2, 7, 3, 5, 7, 3, 4]
private theorem checkC_184 : checkBlk 2949 wC_184 = true := by decide +kernel
private def wC_185 : List ℕ := [0, 5, 0, 2, 1, 2, 8, 13, 0, 7, 1, 2, 4, 5, 4, 0]
private theorem checkC_185 : checkBlk 2965 wC_185 = true := by decide +kernel
private def wC_186 : List ℕ := [3, 1, 2, 11, 4, 10, 11, 3, 9, 5, 6, 4, 6, 0, 7, 1]
private theorem checkC_186 : checkBlk 2981 wC_186 = true := by decide +kernel
private def wC_187 : List ℕ := [0, 8, 1, 2]
private theorem checkC_187 : checkBlk 2997 wC_187 = true := by decide +kernel

end OEIS_A239617_H1

theorem OMA.solution : OMA.R_oeis_a239617_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_187 : n ≤ 1508
  · by_cases h_0_93 : n ≤ 756
    · by_cases h_0_46 : n ≤ 388
      · by_cases h_0_23 : n ≤ 196
        · by_cases h_0_11 : n ≤ 100
          · by_cases h_0_5 : n ≤ 52
            · by_cases h_0_2 : n ≤ 36
              · by_cases h_0_1 : n ≤ 20
                · have hlen : n - 5 < OEIS_A239617_H1.wC_0.length := by
                    change n - 5 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 5 _ OEIS_A239617_H1.checkC_0 (n - 5) hlen
                  rw [show 5 + (n - 5) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 21 < OEIS_A239617_H1.wC_1.length := by
                    change n - 21 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 21 _ OEIS_A239617_H1.checkC_1 (n - 21) hlen
                  rw [show 21 + (n - 21) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 37 < OEIS_A239617_H1.wC_2.length := by
                  change n - 37 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 37 _ OEIS_A239617_H1.checkC_2 (n - 37) hlen
                rw [show 37 + (n - 37) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_3_5 : n ≤ 84
              · by_cases h_3_4 : n ≤ 68
                · have hlen : n - 53 < OEIS_A239617_H1.wC_3.length := by
                    change n - 53 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 53 _ OEIS_A239617_H1.checkC_3 (n - 53) hlen
                  rw [show 53 + (n - 53) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 69 < OEIS_A239617_H1.wC_4.length := by
                    change n - 69 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 69 _ OEIS_A239617_H1.checkC_4 (n - 69) hlen
                  rw [show 69 + (n - 69) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 85 < OEIS_A239617_H1.wC_5.length := by
                  change n - 85 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 85 _ OEIS_A239617_H1.checkC_5 (n - 85) hlen
                rw [show 85 + (n - 85) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_6_11 : n ≤ 148
            · by_cases h_6_8 : n ≤ 132
              · by_cases h_6_7 : n ≤ 116
                · have hlen : n - 101 < OEIS_A239617_H1.wC_6.length := by
                    change n - 101 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 101 _ OEIS_A239617_H1.checkC_6 (n - 101) hlen
                  rw [show 101 + (n - 101) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 117 < OEIS_A239617_H1.wC_7.length := by
                    change n - 117 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 117 _ OEIS_A239617_H1.checkC_7 (n - 117) hlen
                  rw [show 117 + (n - 117) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 133 < OEIS_A239617_H1.wC_8.length := by
                  change n - 133 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 133 _ OEIS_A239617_H1.checkC_8 (n - 133) hlen
                rw [show 133 + (n - 133) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_9_11 : n ≤ 180
              · by_cases h_9_10 : n ≤ 164
                · have hlen : n - 149 < OEIS_A239617_H1.wC_9.length := by
                    change n - 149 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 149 _ OEIS_A239617_H1.checkC_9 (n - 149) hlen
                  rw [show 149 + (n - 149) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 165 < OEIS_A239617_H1.wC_10.length := by
                    change n - 165 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 165 _ OEIS_A239617_H1.checkC_10 (n - 165) hlen
                  rw [show 165 + (n - 165) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 181 < OEIS_A239617_H1.wC_11.length := by
                  change n - 181 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 181 _ OEIS_A239617_H1.checkC_11 (n - 181) hlen
                rw [show 181 + (n - 181) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
        · by_cases h_12_23 : n ≤ 292
          · by_cases h_12_17 : n ≤ 244
            · by_cases h_12_14 : n ≤ 228
              · by_cases h_12_13 : n ≤ 212
                · have hlen : n - 197 < OEIS_A239617_H1.wC_12.length := by
                    change n - 197 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 197 _ OEIS_A239617_H1.checkC_12 (n - 197) hlen
                  rw [show 197 + (n - 197) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 213 < OEIS_A239617_H1.wC_13.length := by
                    change n - 213 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 213 _ OEIS_A239617_H1.checkC_13 (n - 213) hlen
                  rw [show 213 + (n - 213) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 229 < OEIS_A239617_H1.wC_14.length := by
                  change n - 229 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 229 _ OEIS_A239617_H1.checkC_14 (n - 229) hlen
                rw [show 229 + (n - 229) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_15_17 : n ≤ 276
              · by_cases h_15_16 : n ≤ 260
                · have hlen : n - 245 < OEIS_A239617_H1.wC_15.length := by
                    change n - 245 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 245 _ OEIS_A239617_H1.checkC_15 (n - 245) hlen
                  rw [show 245 + (n - 245) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 261 < OEIS_A239617_H1.wC_16.length := by
                    change n - 261 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 261 _ OEIS_A239617_H1.checkC_16 (n - 261) hlen
                  rw [show 261 + (n - 261) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 277 < OEIS_A239617_H1.wC_17.length := by
                  change n - 277 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 277 _ OEIS_A239617_H1.checkC_17 (n - 277) hlen
                rw [show 277 + (n - 277) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_18_23 : n ≤ 340
            · by_cases h_18_20 : n ≤ 324
              · by_cases h_18_19 : n ≤ 308
                · have hlen : n - 293 < OEIS_A239617_H1.wC_18.length := by
                    change n - 293 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 293 _ OEIS_A239617_H1.checkC_18 (n - 293) hlen
                  rw [show 293 + (n - 293) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 309 < OEIS_A239617_H1.wC_19.length := by
                    change n - 309 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 309 _ OEIS_A239617_H1.checkC_19 (n - 309) hlen
                  rw [show 309 + (n - 309) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 325 < OEIS_A239617_H1.wC_20.length := by
                  change n - 325 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 325 _ OEIS_A239617_H1.checkC_20 (n - 325) hlen
                rw [show 325 + (n - 325) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_21_23 : n ≤ 372
              · by_cases h_21_22 : n ≤ 356
                · have hlen : n - 341 < OEIS_A239617_H1.wC_21.length := by
                    change n - 341 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 341 _ OEIS_A239617_H1.checkC_21 (n - 341) hlen
                  rw [show 341 + (n - 341) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 357 < OEIS_A239617_H1.wC_22.length := by
                    change n - 357 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 357 _ OEIS_A239617_H1.checkC_22 (n - 357) hlen
                  rw [show 357 + (n - 357) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 373 < OEIS_A239617_H1.wC_23.length := by
                  change n - 373 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 373 _ OEIS_A239617_H1.checkC_23 (n - 373) hlen
                rw [show 373 + (n - 373) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
      · by_cases h_24_46 : n ≤ 580
        · by_cases h_24_35 : n ≤ 484
          · by_cases h_24_29 : n ≤ 436
            · by_cases h_24_26 : n ≤ 420
              · by_cases h_24_25 : n ≤ 404
                · have hlen : n - 389 < OEIS_A239617_H1.wC_24.length := by
                    change n - 389 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 389 _ OEIS_A239617_H1.checkC_24 (n - 389) hlen
                  rw [show 389 + (n - 389) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 405 < OEIS_A239617_H1.wC_25.length := by
                    change n - 405 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 405 _ OEIS_A239617_H1.checkC_25 (n - 405) hlen
                  rw [show 405 + (n - 405) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 421 < OEIS_A239617_H1.wC_26.length := by
                  change n - 421 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 421 _ OEIS_A239617_H1.checkC_26 (n - 421) hlen
                rw [show 421 + (n - 421) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_27_29 : n ≤ 468
              · by_cases h_27_28 : n ≤ 452
                · have hlen : n - 437 < OEIS_A239617_H1.wC_27.length := by
                    change n - 437 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 437 _ OEIS_A239617_H1.checkC_27 (n - 437) hlen
                  rw [show 437 + (n - 437) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 453 < OEIS_A239617_H1.wC_28.length := by
                    change n - 453 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 453 _ OEIS_A239617_H1.checkC_28 (n - 453) hlen
                  rw [show 453 + (n - 453) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 469 < OEIS_A239617_H1.wC_29.length := by
                  change n - 469 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 469 _ OEIS_A239617_H1.checkC_29 (n - 469) hlen
                rw [show 469 + (n - 469) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_30_35 : n ≤ 532
            · by_cases h_30_32 : n ≤ 516
              · by_cases h_30_31 : n ≤ 500
                · have hlen : n - 485 < OEIS_A239617_H1.wC_30.length := by
                    change n - 485 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 485 _ OEIS_A239617_H1.checkC_30 (n - 485) hlen
                  rw [show 485 + (n - 485) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 501 < OEIS_A239617_H1.wC_31.length := by
                    change n - 501 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 501 _ OEIS_A239617_H1.checkC_31 (n - 501) hlen
                  rw [show 501 + (n - 501) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 517 < OEIS_A239617_H1.wC_32.length := by
                  change n - 517 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 517 _ OEIS_A239617_H1.checkC_32 (n - 517) hlen
                rw [show 517 + (n - 517) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_33_35 : n ≤ 564
              · by_cases h_33_34 : n ≤ 548
                · have hlen : n - 533 < OEIS_A239617_H1.wC_33.length := by
                    change n - 533 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 533 _ OEIS_A239617_H1.checkC_33 (n - 533) hlen
                  rw [show 533 + (n - 533) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 549 < OEIS_A239617_H1.wC_34.length := by
                    change n - 549 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 549 _ OEIS_A239617_H1.checkC_34 (n - 549) hlen
                  rw [show 549 + (n - 549) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 565 < OEIS_A239617_H1.wC_35.length := by
                  change n - 565 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 565 _ OEIS_A239617_H1.checkC_35 (n - 565) hlen
                rw [show 565 + (n - 565) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
        · by_cases h_36_46 : n ≤ 676
          · by_cases h_36_41 : n ≤ 628
            · by_cases h_36_38 : n ≤ 612
              · by_cases h_36_37 : n ≤ 596
                · have hlen : n - 581 < OEIS_A239617_H1.wC_36.length := by
                    change n - 581 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 581 _ OEIS_A239617_H1.checkC_36 (n - 581) hlen
                  rw [show 581 + (n - 581) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 597 < OEIS_A239617_H1.wC_37.length := by
                    change n - 597 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 597 _ OEIS_A239617_H1.checkC_37 (n - 597) hlen
                  rw [show 597 + (n - 597) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 613 < OEIS_A239617_H1.wC_38.length := by
                  change n - 613 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 613 _ OEIS_A239617_H1.checkC_38 (n - 613) hlen
                rw [show 613 + (n - 613) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_39_41 : n ≤ 660
              · by_cases h_39_40 : n ≤ 644
                · have hlen : n - 629 < OEIS_A239617_H1.wC_39.length := by
                    change n - 629 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 629 _ OEIS_A239617_H1.checkC_39 (n - 629) hlen
                  rw [show 629 + (n - 629) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 645 < OEIS_A239617_H1.wC_40.length := by
                    change n - 645 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 645 _ OEIS_A239617_H1.checkC_40 (n - 645) hlen
                  rw [show 645 + (n - 645) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 661 < OEIS_A239617_H1.wC_41.length := by
                  change n - 661 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 661 _ OEIS_A239617_H1.checkC_41 (n - 661) hlen
                rw [show 661 + (n - 661) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_42_46 : n ≤ 724
            · by_cases h_42_44 : n ≤ 708
              · by_cases h_42_43 : n ≤ 692
                · have hlen : n - 677 < OEIS_A239617_H1.wC_42.length := by
                    change n - 677 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 677 _ OEIS_A239617_H1.checkC_42 (n - 677) hlen
                  rw [show 677 + (n - 677) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 693 < OEIS_A239617_H1.wC_43.length := by
                    change n - 693 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 693 _ OEIS_A239617_H1.checkC_43 (n - 693) hlen
                  rw [show 693 + (n - 693) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 709 < OEIS_A239617_H1.wC_44.length := by
                  change n - 709 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 709 _ OEIS_A239617_H1.checkC_44 (n - 709) hlen
                rw [show 709 + (n - 709) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_45_46 : n ≤ 740
              · have hlen : n - 725 < OEIS_A239617_H1.wC_45.length := by
                  change n - 725 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 725 _ OEIS_A239617_H1.checkC_45 (n - 725) hlen
                rw [show 725 + (n - 725) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 741 < OEIS_A239617_H1.wC_46.length := by
                  change n - 741 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 741 _ OEIS_A239617_H1.checkC_46 (n - 741) hlen
                rw [show 741 + (n - 741) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
    · by_cases h_47_93 : n ≤ 1140
      · by_cases h_47_70 : n ≤ 948
        · by_cases h_47_58 : n ≤ 852
          · by_cases h_47_52 : n ≤ 804
            · by_cases h_47_49 : n ≤ 788
              · by_cases h_47_48 : n ≤ 772
                · have hlen : n - 757 < OEIS_A239617_H1.wC_47.length := by
                    change n - 757 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 757 _ OEIS_A239617_H1.checkC_47 (n - 757) hlen
                  rw [show 757 + (n - 757) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 773 < OEIS_A239617_H1.wC_48.length := by
                    change n - 773 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 773 _ OEIS_A239617_H1.checkC_48 (n - 773) hlen
                  rw [show 773 + (n - 773) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 789 < OEIS_A239617_H1.wC_49.length := by
                  change n - 789 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 789 _ OEIS_A239617_H1.checkC_49 (n - 789) hlen
                rw [show 789 + (n - 789) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_50_52 : n ≤ 836
              · by_cases h_50_51 : n ≤ 820
                · have hlen : n - 805 < OEIS_A239617_H1.wC_50.length := by
                    change n - 805 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 805 _ OEIS_A239617_H1.checkC_50 (n - 805) hlen
                  rw [show 805 + (n - 805) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 821 < OEIS_A239617_H1.wC_51.length := by
                    change n - 821 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 821 _ OEIS_A239617_H1.checkC_51 (n - 821) hlen
                  rw [show 821 + (n - 821) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 837 < OEIS_A239617_H1.wC_52.length := by
                  change n - 837 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 837 _ OEIS_A239617_H1.checkC_52 (n - 837) hlen
                rw [show 837 + (n - 837) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_53_58 : n ≤ 900
            · by_cases h_53_55 : n ≤ 884
              · by_cases h_53_54 : n ≤ 868
                · have hlen : n - 853 < OEIS_A239617_H1.wC_53.length := by
                    change n - 853 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 853 _ OEIS_A239617_H1.checkC_53 (n - 853) hlen
                  rw [show 853 + (n - 853) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 869 < OEIS_A239617_H1.wC_54.length := by
                    change n - 869 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 869 _ OEIS_A239617_H1.checkC_54 (n - 869) hlen
                  rw [show 869 + (n - 869) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 885 < OEIS_A239617_H1.wC_55.length := by
                  change n - 885 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 885 _ OEIS_A239617_H1.checkC_55 (n - 885) hlen
                rw [show 885 + (n - 885) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_56_58 : n ≤ 932
              · by_cases h_56_57 : n ≤ 916
                · have hlen : n - 901 < OEIS_A239617_H1.wC_56.length := by
                    change n - 901 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 901 _ OEIS_A239617_H1.checkC_56 (n - 901) hlen
                  rw [show 901 + (n - 901) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 917 < OEIS_A239617_H1.wC_57.length := by
                    change n - 917 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 917 _ OEIS_A239617_H1.checkC_57 (n - 917) hlen
                  rw [show 917 + (n - 917) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 933 < OEIS_A239617_H1.wC_58.length := by
                  change n - 933 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 933 _ OEIS_A239617_H1.checkC_58 (n - 933) hlen
                rw [show 933 + (n - 933) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
        · by_cases h_59_70 : n ≤ 1044
          · by_cases h_59_64 : n ≤ 996
            · by_cases h_59_61 : n ≤ 980
              · by_cases h_59_60 : n ≤ 964
                · have hlen : n - 949 < OEIS_A239617_H1.wC_59.length := by
                    change n - 949 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 949 _ OEIS_A239617_H1.checkC_59 (n - 949) hlen
                  rw [show 949 + (n - 949) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 965 < OEIS_A239617_H1.wC_60.length := by
                    change n - 965 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 965 _ OEIS_A239617_H1.checkC_60 (n - 965) hlen
                  rw [show 965 + (n - 965) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 981 < OEIS_A239617_H1.wC_61.length := by
                  change n - 981 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 981 _ OEIS_A239617_H1.checkC_61 (n - 981) hlen
                rw [show 981 + (n - 981) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_62_64 : n ≤ 1028
              · by_cases h_62_63 : n ≤ 1012
                · have hlen : n - 997 < OEIS_A239617_H1.wC_62.length := by
                    change n - 997 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 997 _ OEIS_A239617_H1.checkC_62 (n - 997) hlen
                  rw [show 997 + (n - 997) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1013 < OEIS_A239617_H1.wC_63.length := by
                    change n - 1013 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1013 _ OEIS_A239617_H1.checkC_63 (n - 1013) hlen
                  rw [show 1013 + (n - 1013) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1029 < OEIS_A239617_H1.wC_64.length := by
                  change n - 1029 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1029 _ OEIS_A239617_H1.checkC_64 (n - 1029) hlen
                rw [show 1029 + (n - 1029) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_65_70 : n ≤ 1092
            · by_cases h_65_67 : n ≤ 1076
              · by_cases h_65_66 : n ≤ 1060
                · have hlen : n - 1045 < OEIS_A239617_H1.wC_65.length := by
                    change n - 1045 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1045 _ OEIS_A239617_H1.checkC_65 (n - 1045) hlen
                  rw [show 1045 + (n - 1045) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1061 < OEIS_A239617_H1.wC_66.length := by
                    change n - 1061 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1061 _ OEIS_A239617_H1.checkC_66 (n - 1061) hlen
                  rw [show 1061 + (n - 1061) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1077 < OEIS_A239617_H1.wC_67.length := by
                  change n - 1077 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1077 _ OEIS_A239617_H1.checkC_67 (n - 1077) hlen
                rw [show 1077 + (n - 1077) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_68_70 : n ≤ 1124
              · by_cases h_68_69 : n ≤ 1108
                · have hlen : n - 1093 < OEIS_A239617_H1.wC_68.length := by
                    change n - 1093 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1093 _ OEIS_A239617_H1.checkC_68 (n - 1093) hlen
                  rw [show 1093 + (n - 1093) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1109 < OEIS_A239617_H1.wC_69.length := by
                    change n - 1109 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1109 _ OEIS_A239617_H1.checkC_69 (n - 1109) hlen
                  rw [show 1109 + (n - 1109) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1125 < OEIS_A239617_H1.wC_70.length := by
                  change n - 1125 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1125 _ OEIS_A239617_H1.checkC_70 (n - 1125) hlen
                rw [show 1125 + (n - 1125) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
      · by_cases h_71_93 : n ≤ 1332
        · by_cases h_71_82 : n ≤ 1236
          · by_cases h_71_76 : n ≤ 1188
            · by_cases h_71_73 : n ≤ 1172
              · by_cases h_71_72 : n ≤ 1156
                · have hlen : n - 1141 < OEIS_A239617_H1.wC_71.length := by
                    change n - 1141 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1141 _ OEIS_A239617_H1.checkC_71 (n - 1141) hlen
                  rw [show 1141 + (n - 1141) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1157 < OEIS_A239617_H1.wC_72.length := by
                    change n - 1157 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1157 _ OEIS_A239617_H1.checkC_72 (n - 1157) hlen
                  rw [show 1157 + (n - 1157) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1173 < OEIS_A239617_H1.wC_73.length := by
                  change n - 1173 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1173 _ OEIS_A239617_H1.checkC_73 (n - 1173) hlen
                rw [show 1173 + (n - 1173) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_74_76 : n ≤ 1220
              · by_cases h_74_75 : n ≤ 1204
                · have hlen : n - 1189 < OEIS_A239617_H1.wC_74.length := by
                    change n - 1189 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1189 _ OEIS_A239617_H1.checkC_74 (n - 1189) hlen
                  rw [show 1189 + (n - 1189) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1205 < OEIS_A239617_H1.wC_75.length := by
                    change n - 1205 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1205 _ OEIS_A239617_H1.checkC_75 (n - 1205) hlen
                  rw [show 1205 + (n - 1205) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1221 < OEIS_A239617_H1.wC_76.length := by
                  change n - 1221 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1221 _ OEIS_A239617_H1.checkC_76 (n - 1221) hlen
                rw [show 1221 + (n - 1221) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_77_82 : n ≤ 1284
            · by_cases h_77_79 : n ≤ 1268
              · by_cases h_77_78 : n ≤ 1252
                · have hlen : n - 1237 < OEIS_A239617_H1.wC_77.length := by
                    change n - 1237 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1237 _ OEIS_A239617_H1.checkC_77 (n - 1237) hlen
                  rw [show 1237 + (n - 1237) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1253 < OEIS_A239617_H1.wC_78.length := by
                    change n - 1253 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1253 _ OEIS_A239617_H1.checkC_78 (n - 1253) hlen
                  rw [show 1253 + (n - 1253) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1269 < OEIS_A239617_H1.wC_79.length := by
                  change n - 1269 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1269 _ OEIS_A239617_H1.checkC_79 (n - 1269) hlen
                rw [show 1269 + (n - 1269) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_80_82 : n ≤ 1316
              · by_cases h_80_81 : n ≤ 1300
                · have hlen : n - 1285 < OEIS_A239617_H1.wC_80.length := by
                    change n - 1285 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1285 _ OEIS_A239617_H1.checkC_80 (n - 1285) hlen
                  rw [show 1285 + (n - 1285) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1301 < OEIS_A239617_H1.wC_81.length := by
                    change n - 1301 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1301 _ OEIS_A239617_H1.checkC_81 (n - 1301) hlen
                  rw [show 1301 + (n - 1301) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1317 < OEIS_A239617_H1.wC_82.length := by
                  change n - 1317 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1317 _ OEIS_A239617_H1.checkC_82 (n - 1317) hlen
                rw [show 1317 + (n - 1317) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
        · by_cases h_83_93 : n ≤ 1428
          · by_cases h_83_88 : n ≤ 1380
            · by_cases h_83_85 : n ≤ 1364
              · by_cases h_83_84 : n ≤ 1348
                · have hlen : n - 1333 < OEIS_A239617_H1.wC_83.length := by
                    change n - 1333 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1333 _ OEIS_A239617_H1.checkC_83 (n - 1333) hlen
                  rw [show 1333 + (n - 1333) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1349 < OEIS_A239617_H1.wC_84.length := by
                    change n - 1349 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1349 _ OEIS_A239617_H1.checkC_84 (n - 1349) hlen
                  rw [show 1349 + (n - 1349) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1365 < OEIS_A239617_H1.wC_85.length := by
                  change n - 1365 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1365 _ OEIS_A239617_H1.checkC_85 (n - 1365) hlen
                rw [show 1365 + (n - 1365) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_86_88 : n ≤ 1412
              · by_cases h_86_87 : n ≤ 1396
                · have hlen : n - 1381 < OEIS_A239617_H1.wC_86.length := by
                    change n - 1381 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1381 _ OEIS_A239617_H1.checkC_86 (n - 1381) hlen
                  rw [show 1381 + (n - 1381) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1397 < OEIS_A239617_H1.wC_87.length := by
                    change n - 1397 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1397 _ OEIS_A239617_H1.checkC_87 (n - 1397) hlen
                  rw [show 1397 + (n - 1397) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1413 < OEIS_A239617_H1.wC_88.length := by
                  change n - 1413 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1413 _ OEIS_A239617_H1.checkC_88 (n - 1413) hlen
                rw [show 1413 + (n - 1413) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_89_93 : n ≤ 1476
            · by_cases h_89_91 : n ≤ 1460
              · by_cases h_89_90 : n ≤ 1444
                · have hlen : n - 1429 < OEIS_A239617_H1.wC_89.length := by
                    change n - 1429 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1429 _ OEIS_A239617_H1.checkC_89 (n - 1429) hlen
                  rw [show 1429 + (n - 1429) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1445 < OEIS_A239617_H1.wC_90.length := by
                    change n - 1445 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1445 _ OEIS_A239617_H1.checkC_90 (n - 1445) hlen
                  rw [show 1445 + (n - 1445) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1461 < OEIS_A239617_H1.wC_91.length := by
                  change n - 1461 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1461 _ OEIS_A239617_H1.checkC_91 (n - 1461) hlen
                rw [show 1461 + (n - 1461) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_92_93 : n ≤ 1492
              · have hlen : n - 1477 < OEIS_A239617_H1.wC_92.length := by
                  change n - 1477 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1477 _ OEIS_A239617_H1.checkC_92 (n - 1477) hlen
                rw [show 1477 + (n - 1477) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1493 < OEIS_A239617_H1.wC_93.length := by
                  change n - 1493 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1493 _ OEIS_A239617_H1.checkC_93 (n - 1493) hlen
                rw [show 1493 + (n - 1493) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
  · by_cases h_94_187 : n ≤ 2260
    · by_cases h_94_140 : n ≤ 1892
      · by_cases h_94_117 : n ≤ 1700
        · by_cases h_94_105 : n ≤ 1604
          · by_cases h_94_99 : n ≤ 1556
            · by_cases h_94_96 : n ≤ 1540
              · by_cases h_94_95 : n ≤ 1524
                · have hlen : n - 1509 < OEIS_A239617_H1.wC_94.length := by
                    change n - 1509 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1509 _ OEIS_A239617_H1.checkC_94 (n - 1509) hlen
                  rw [show 1509 + (n - 1509) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1525 < OEIS_A239617_H1.wC_95.length := by
                    change n - 1525 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1525 _ OEIS_A239617_H1.checkC_95 (n - 1525) hlen
                  rw [show 1525 + (n - 1525) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1541 < OEIS_A239617_H1.wC_96.length := by
                  change n - 1541 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1541 _ OEIS_A239617_H1.checkC_96 (n - 1541) hlen
                rw [show 1541 + (n - 1541) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_97_99 : n ≤ 1588
              · by_cases h_97_98 : n ≤ 1572
                · have hlen : n - 1557 < OEIS_A239617_H1.wC_97.length := by
                    change n - 1557 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1557 _ OEIS_A239617_H1.checkC_97 (n - 1557) hlen
                  rw [show 1557 + (n - 1557) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1573 < OEIS_A239617_H1.wC_98.length := by
                    change n - 1573 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1573 _ OEIS_A239617_H1.checkC_98 (n - 1573) hlen
                  rw [show 1573 + (n - 1573) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1589 < OEIS_A239617_H1.wC_99.length := by
                  change n - 1589 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1589 _ OEIS_A239617_H1.checkC_99 (n - 1589) hlen
                rw [show 1589 + (n - 1589) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_100_105 : n ≤ 1652
            · by_cases h_100_102 : n ≤ 1636
              · by_cases h_100_101 : n ≤ 1620
                · have hlen : n - 1605 < OEIS_A239617_H1.wC_100.length := by
                    change n - 1605 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1605 _ OEIS_A239617_H1.checkC_100 (n - 1605) hlen
                  rw [show 1605 + (n - 1605) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1621 < OEIS_A239617_H1.wC_101.length := by
                    change n - 1621 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1621 _ OEIS_A239617_H1.checkC_101 (n - 1621) hlen
                  rw [show 1621 + (n - 1621) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1637 < OEIS_A239617_H1.wC_102.length := by
                  change n - 1637 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1637 _ OEIS_A239617_H1.checkC_102 (n - 1637) hlen
                rw [show 1637 + (n - 1637) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_103_105 : n ≤ 1684
              · by_cases h_103_104 : n ≤ 1668
                · have hlen : n - 1653 < OEIS_A239617_H1.wC_103.length := by
                    change n - 1653 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1653 _ OEIS_A239617_H1.checkC_103 (n - 1653) hlen
                  rw [show 1653 + (n - 1653) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1669 < OEIS_A239617_H1.wC_104.length := by
                    change n - 1669 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1669 _ OEIS_A239617_H1.checkC_104 (n - 1669) hlen
                  rw [show 1669 + (n - 1669) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1685 < OEIS_A239617_H1.wC_105.length := by
                  change n - 1685 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1685 _ OEIS_A239617_H1.checkC_105 (n - 1685) hlen
                rw [show 1685 + (n - 1685) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
        · by_cases h_106_117 : n ≤ 1796
          · by_cases h_106_111 : n ≤ 1748
            · by_cases h_106_108 : n ≤ 1732
              · by_cases h_106_107 : n ≤ 1716
                · have hlen : n - 1701 < OEIS_A239617_H1.wC_106.length := by
                    change n - 1701 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1701 _ OEIS_A239617_H1.checkC_106 (n - 1701) hlen
                  rw [show 1701 + (n - 1701) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1717 < OEIS_A239617_H1.wC_107.length := by
                    change n - 1717 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1717 _ OEIS_A239617_H1.checkC_107 (n - 1717) hlen
                  rw [show 1717 + (n - 1717) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1733 < OEIS_A239617_H1.wC_108.length := by
                  change n - 1733 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1733 _ OEIS_A239617_H1.checkC_108 (n - 1733) hlen
                rw [show 1733 + (n - 1733) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_109_111 : n ≤ 1780
              · by_cases h_109_110 : n ≤ 1764
                · have hlen : n - 1749 < OEIS_A239617_H1.wC_109.length := by
                    change n - 1749 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1749 _ OEIS_A239617_H1.checkC_109 (n - 1749) hlen
                  rw [show 1749 + (n - 1749) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1765 < OEIS_A239617_H1.wC_110.length := by
                    change n - 1765 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1765 _ OEIS_A239617_H1.checkC_110 (n - 1765) hlen
                  rw [show 1765 + (n - 1765) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1781 < OEIS_A239617_H1.wC_111.length := by
                  change n - 1781 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1781 _ OEIS_A239617_H1.checkC_111 (n - 1781) hlen
                rw [show 1781 + (n - 1781) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_112_117 : n ≤ 1844
            · by_cases h_112_114 : n ≤ 1828
              · by_cases h_112_113 : n ≤ 1812
                · have hlen : n - 1797 < OEIS_A239617_H1.wC_112.length := by
                    change n - 1797 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1797 _ OEIS_A239617_H1.checkC_112 (n - 1797) hlen
                  rw [show 1797 + (n - 1797) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1813 < OEIS_A239617_H1.wC_113.length := by
                    change n - 1813 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1813 _ OEIS_A239617_H1.checkC_113 (n - 1813) hlen
                  rw [show 1813 + (n - 1813) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1829 < OEIS_A239617_H1.wC_114.length := by
                  change n - 1829 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1829 _ OEIS_A239617_H1.checkC_114 (n - 1829) hlen
                rw [show 1829 + (n - 1829) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_115_117 : n ≤ 1876
              · by_cases h_115_116 : n ≤ 1860
                · have hlen : n - 1845 < OEIS_A239617_H1.wC_115.length := by
                    change n - 1845 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1845 _ OEIS_A239617_H1.checkC_115 (n - 1845) hlen
                  rw [show 1845 + (n - 1845) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1861 < OEIS_A239617_H1.wC_116.length := by
                    change n - 1861 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1861 _ OEIS_A239617_H1.checkC_116 (n - 1861) hlen
                  rw [show 1861 + (n - 1861) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1877 < OEIS_A239617_H1.wC_117.length := by
                  change n - 1877 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1877 _ OEIS_A239617_H1.checkC_117 (n - 1877) hlen
                rw [show 1877 + (n - 1877) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
      · by_cases h_118_140 : n ≤ 2084
        · by_cases h_118_129 : n ≤ 1988
          · by_cases h_118_123 : n ≤ 1940
            · by_cases h_118_120 : n ≤ 1924
              · by_cases h_118_119 : n ≤ 1908
                · have hlen : n - 1893 < OEIS_A239617_H1.wC_118.length := by
                    change n - 1893 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1893 _ OEIS_A239617_H1.checkC_118 (n - 1893) hlen
                  rw [show 1893 + (n - 1893) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1909 < OEIS_A239617_H1.wC_119.length := by
                    change n - 1909 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1909 _ OEIS_A239617_H1.checkC_119 (n - 1909) hlen
                  rw [show 1909 + (n - 1909) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1925 < OEIS_A239617_H1.wC_120.length := by
                  change n - 1925 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1925 _ OEIS_A239617_H1.checkC_120 (n - 1925) hlen
                rw [show 1925 + (n - 1925) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_121_123 : n ≤ 1972
              · by_cases h_121_122 : n ≤ 1956
                · have hlen : n - 1941 < OEIS_A239617_H1.wC_121.length := by
                    change n - 1941 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1941 _ OEIS_A239617_H1.checkC_121 (n - 1941) hlen
                  rw [show 1941 + (n - 1941) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 1957 < OEIS_A239617_H1.wC_122.length := by
                    change n - 1957 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1957 _ OEIS_A239617_H1.checkC_122 (n - 1957) hlen
                  rw [show 1957 + (n - 1957) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 1973 < OEIS_A239617_H1.wC_123.length := by
                  change n - 1973 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 1973 _ OEIS_A239617_H1.checkC_123 (n - 1973) hlen
                rw [show 1973 + (n - 1973) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_124_129 : n ≤ 2036
            · by_cases h_124_126 : n ≤ 2020
              · by_cases h_124_125 : n ≤ 2004
                · have hlen : n - 1989 < OEIS_A239617_H1.wC_124.length := by
                    change n - 1989 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 1989 _ OEIS_A239617_H1.checkC_124 (n - 1989) hlen
                  rw [show 1989 + (n - 1989) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2005 < OEIS_A239617_H1.wC_125.length := by
                    change n - 2005 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2005 _ OEIS_A239617_H1.checkC_125 (n - 2005) hlen
                  rw [show 2005 + (n - 2005) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2021 < OEIS_A239617_H1.wC_126.length := by
                  change n - 2021 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2021 _ OEIS_A239617_H1.checkC_126 (n - 2021) hlen
                rw [show 2021 + (n - 2021) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_127_129 : n ≤ 2068
              · by_cases h_127_128 : n ≤ 2052
                · have hlen : n - 2037 < OEIS_A239617_H1.wC_127.length := by
                    change n - 2037 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2037 _ OEIS_A239617_H1.checkC_127 (n - 2037) hlen
                  rw [show 2037 + (n - 2037) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2053 < OEIS_A239617_H1.wC_128.length := by
                    change n - 2053 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2053 _ OEIS_A239617_H1.checkC_128 (n - 2053) hlen
                  rw [show 2053 + (n - 2053) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2069 < OEIS_A239617_H1.wC_129.length := by
                  change n - 2069 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2069 _ OEIS_A239617_H1.checkC_129 (n - 2069) hlen
                rw [show 2069 + (n - 2069) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
        · by_cases h_130_140 : n ≤ 2180
          · by_cases h_130_135 : n ≤ 2132
            · by_cases h_130_132 : n ≤ 2116
              · by_cases h_130_131 : n ≤ 2100
                · have hlen : n - 2085 < OEIS_A239617_H1.wC_130.length := by
                    change n - 2085 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2085 _ OEIS_A239617_H1.checkC_130 (n - 2085) hlen
                  rw [show 2085 + (n - 2085) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2101 < OEIS_A239617_H1.wC_131.length := by
                    change n - 2101 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2101 _ OEIS_A239617_H1.checkC_131 (n - 2101) hlen
                  rw [show 2101 + (n - 2101) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2117 < OEIS_A239617_H1.wC_132.length := by
                  change n - 2117 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2117 _ OEIS_A239617_H1.checkC_132 (n - 2117) hlen
                rw [show 2117 + (n - 2117) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_133_135 : n ≤ 2164
              · by_cases h_133_134 : n ≤ 2148
                · have hlen : n - 2133 < OEIS_A239617_H1.wC_133.length := by
                    change n - 2133 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2133 _ OEIS_A239617_H1.checkC_133 (n - 2133) hlen
                  rw [show 2133 + (n - 2133) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2149 < OEIS_A239617_H1.wC_134.length := by
                    change n - 2149 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2149 _ OEIS_A239617_H1.checkC_134 (n - 2149) hlen
                  rw [show 2149 + (n - 2149) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2165 < OEIS_A239617_H1.wC_135.length := by
                  change n - 2165 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2165 _ OEIS_A239617_H1.checkC_135 (n - 2165) hlen
                rw [show 2165 + (n - 2165) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_136_140 : n ≤ 2228
            · by_cases h_136_138 : n ≤ 2212
              · by_cases h_136_137 : n ≤ 2196
                · have hlen : n - 2181 < OEIS_A239617_H1.wC_136.length := by
                    change n - 2181 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2181 _ OEIS_A239617_H1.checkC_136 (n - 2181) hlen
                  rw [show 2181 + (n - 2181) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2197 < OEIS_A239617_H1.wC_137.length := by
                    change n - 2197 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2197 _ OEIS_A239617_H1.checkC_137 (n - 2197) hlen
                  rw [show 2197 + (n - 2197) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2213 < OEIS_A239617_H1.wC_138.length := by
                  change n - 2213 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2213 _ OEIS_A239617_H1.checkC_138 (n - 2213) hlen
                rw [show 2213 + (n - 2213) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_139_140 : n ≤ 2244
              · have hlen : n - 2229 < OEIS_A239617_H1.wC_139.length := by
                  change n - 2229 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2229 _ OEIS_A239617_H1.checkC_139 (n - 2229) hlen
                rw [show 2229 + (n - 2229) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2245 < OEIS_A239617_H1.wC_140.length := by
                  change n - 2245 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2245 _ OEIS_A239617_H1.checkC_140 (n - 2245) hlen
                rw [show 2245 + (n - 2245) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
    · by_cases h_141_187 : n ≤ 2644
      · by_cases h_141_164 : n ≤ 2452
        · by_cases h_141_152 : n ≤ 2356
          · by_cases h_141_146 : n ≤ 2308
            · by_cases h_141_143 : n ≤ 2292
              · by_cases h_141_142 : n ≤ 2276
                · have hlen : n - 2261 < OEIS_A239617_H1.wC_141.length := by
                    change n - 2261 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2261 _ OEIS_A239617_H1.checkC_141 (n - 2261) hlen
                  rw [show 2261 + (n - 2261) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2277 < OEIS_A239617_H1.wC_142.length := by
                    change n - 2277 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2277 _ OEIS_A239617_H1.checkC_142 (n - 2277) hlen
                  rw [show 2277 + (n - 2277) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2293 < OEIS_A239617_H1.wC_143.length := by
                  change n - 2293 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2293 _ OEIS_A239617_H1.checkC_143 (n - 2293) hlen
                rw [show 2293 + (n - 2293) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_144_146 : n ≤ 2340
              · by_cases h_144_145 : n ≤ 2324
                · have hlen : n - 2309 < OEIS_A239617_H1.wC_144.length := by
                    change n - 2309 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2309 _ OEIS_A239617_H1.checkC_144 (n - 2309) hlen
                  rw [show 2309 + (n - 2309) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2325 < OEIS_A239617_H1.wC_145.length := by
                    change n - 2325 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2325 _ OEIS_A239617_H1.checkC_145 (n - 2325) hlen
                  rw [show 2325 + (n - 2325) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2341 < OEIS_A239617_H1.wC_146.length := by
                  change n - 2341 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2341 _ OEIS_A239617_H1.checkC_146 (n - 2341) hlen
                rw [show 2341 + (n - 2341) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_147_152 : n ≤ 2404
            · by_cases h_147_149 : n ≤ 2388
              · by_cases h_147_148 : n ≤ 2372
                · have hlen : n - 2357 < OEIS_A239617_H1.wC_147.length := by
                    change n - 2357 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2357 _ OEIS_A239617_H1.checkC_147 (n - 2357) hlen
                  rw [show 2357 + (n - 2357) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2373 < OEIS_A239617_H1.wC_148.length := by
                    change n - 2373 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2373 _ OEIS_A239617_H1.checkC_148 (n - 2373) hlen
                  rw [show 2373 + (n - 2373) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2389 < OEIS_A239617_H1.wC_149.length := by
                  change n - 2389 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2389 _ OEIS_A239617_H1.checkC_149 (n - 2389) hlen
                rw [show 2389 + (n - 2389) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_150_152 : n ≤ 2436
              · by_cases h_150_151 : n ≤ 2420
                · have hlen : n - 2405 < OEIS_A239617_H1.wC_150.length := by
                    change n - 2405 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2405 _ OEIS_A239617_H1.checkC_150 (n - 2405) hlen
                  rw [show 2405 + (n - 2405) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2421 < OEIS_A239617_H1.wC_151.length := by
                    change n - 2421 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2421 _ OEIS_A239617_H1.checkC_151 (n - 2421) hlen
                  rw [show 2421 + (n - 2421) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2437 < OEIS_A239617_H1.wC_152.length := by
                  change n - 2437 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2437 _ OEIS_A239617_H1.checkC_152 (n - 2437) hlen
                rw [show 2437 + (n - 2437) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
        · by_cases h_153_164 : n ≤ 2548
          · by_cases h_153_158 : n ≤ 2500
            · by_cases h_153_155 : n ≤ 2484
              · by_cases h_153_154 : n ≤ 2468
                · have hlen : n - 2453 < OEIS_A239617_H1.wC_153.length := by
                    change n - 2453 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2453 _ OEIS_A239617_H1.checkC_153 (n - 2453) hlen
                  rw [show 2453 + (n - 2453) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2469 < OEIS_A239617_H1.wC_154.length := by
                    change n - 2469 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2469 _ OEIS_A239617_H1.checkC_154 (n - 2469) hlen
                  rw [show 2469 + (n - 2469) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2485 < OEIS_A239617_H1.wC_155.length := by
                  change n - 2485 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2485 _ OEIS_A239617_H1.checkC_155 (n - 2485) hlen
                rw [show 2485 + (n - 2485) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_156_158 : n ≤ 2532
              · by_cases h_156_157 : n ≤ 2516
                · have hlen : n - 2501 < OEIS_A239617_H1.wC_156.length := by
                    change n - 2501 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2501 _ OEIS_A239617_H1.checkC_156 (n - 2501) hlen
                  rw [show 2501 + (n - 2501) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2517 < OEIS_A239617_H1.wC_157.length := by
                    change n - 2517 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2517 _ OEIS_A239617_H1.checkC_157 (n - 2517) hlen
                  rw [show 2517 + (n - 2517) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2533 < OEIS_A239617_H1.wC_158.length := by
                  change n - 2533 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2533 _ OEIS_A239617_H1.checkC_158 (n - 2533) hlen
                rw [show 2533 + (n - 2533) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_159_164 : n ≤ 2596
            · by_cases h_159_161 : n ≤ 2580
              · by_cases h_159_160 : n ≤ 2564
                · have hlen : n - 2549 < OEIS_A239617_H1.wC_159.length := by
                    change n - 2549 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2549 _ OEIS_A239617_H1.checkC_159 (n - 2549) hlen
                  rw [show 2549 + (n - 2549) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2565 < OEIS_A239617_H1.wC_160.length := by
                    change n - 2565 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2565 _ OEIS_A239617_H1.checkC_160 (n - 2565) hlen
                  rw [show 2565 + (n - 2565) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2581 < OEIS_A239617_H1.wC_161.length := by
                  change n - 2581 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2581 _ OEIS_A239617_H1.checkC_161 (n - 2581) hlen
                rw [show 2581 + (n - 2581) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_162_164 : n ≤ 2628
              · by_cases h_162_163 : n ≤ 2612
                · have hlen : n - 2597 < OEIS_A239617_H1.wC_162.length := by
                    change n - 2597 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2597 _ OEIS_A239617_H1.checkC_162 (n - 2597) hlen
                  rw [show 2597 + (n - 2597) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2613 < OEIS_A239617_H1.wC_163.length := by
                    change n - 2613 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2613 _ OEIS_A239617_H1.checkC_163 (n - 2613) hlen
                  rw [show 2613 + (n - 2613) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2629 < OEIS_A239617_H1.wC_164.length := by
                  change n - 2629 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2629 _ OEIS_A239617_H1.checkC_164 (n - 2629) hlen
                rw [show 2629 + (n - 2629) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
      · by_cases h_165_187 : n ≤ 2836
        · by_cases h_165_176 : n ≤ 2740
          · by_cases h_165_170 : n ≤ 2692
            · by_cases h_165_167 : n ≤ 2676
              · by_cases h_165_166 : n ≤ 2660
                · have hlen : n - 2645 < OEIS_A239617_H1.wC_165.length := by
                    change n - 2645 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2645 _ OEIS_A239617_H1.checkC_165 (n - 2645) hlen
                  rw [show 2645 + (n - 2645) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2661 < OEIS_A239617_H1.wC_166.length := by
                    change n - 2661 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2661 _ OEIS_A239617_H1.checkC_166 (n - 2661) hlen
                  rw [show 2661 + (n - 2661) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2677 < OEIS_A239617_H1.wC_167.length := by
                  change n - 2677 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2677 _ OEIS_A239617_H1.checkC_167 (n - 2677) hlen
                rw [show 2677 + (n - 2677) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_168_170 : n ≤ 2724
              · by_cases h_168_169 : n ≤ 2708
                · have hlen : n - 2693 < OEIS_A239617_H1.wC_168.length := by
                    change n - 2693 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2693 _ OEIS_A239617_H1.checkC_168 (n - 2693) hlen
                  rw [show 2693 + (n - 2693) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2709 < OEIS_A239617_H1.wC_169.length := by
                    change n - 2709 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2709 _ OEIS_A239617_H1.checkC_169 (n - 2709) hlen
                  rw [show 2709 + (n - 2709) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2725 < OEIS_A239617_H1.wC_170.length := by
                  change n - 2725 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2725 _ OEIS_A239617_H1.checkC_170 (n - 2725) hlen
                rw [show 2725 + (n - 2725) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_171_176 : n ≤ 2788
            · by_cases h_171_173 : n ≤ 2772
              · by_cases h_171_172 : n ≤ 2756
                · have hlen : n - 2741 < OEIS_A239617_H1.wC_171.length := by
                    change n - 2741 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2741 _ OEIS_A239617_H1.checkC_171 (n - 2741) hlen
                  rw [show 2741 + (n - 2741) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2757 < OEIS_A239617_H1.wC_172.length := by
                    change n - 2757 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2757 _ OEIS_A239617_H1.checkC_172 (n - 2757) hlen
                  rw [show 2757 + (n - 2757) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2773 < OEIS_A239617_H1.wC_173.length := by
                  change n - 2773 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2773 _ OEIS_A239617_H1.checkC_173 (n - 2773) hlen
                rw [show 2773 + (n - 2773) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_174_176 : n ≤ 2820
              · by_cases h_174_175 : n ≤ 2804
                · have hlen : n - 2789 < OEIS_A239617_H1.wC_174.length := by
                    change n - 2789 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2789 _ OEIS_A239617_H1.checkC_174 (n - 2789) hlen
                  rw [show 2789 + (n - 2789) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2805 < OEIS_A239617_H1.wC_175.length := by
                    change n - 2805 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2805 _ OEIS_A239617_H1.checkC_175 (n - 2805) hlen
                  rw [show 2805 + (n - 2805) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2821 < OEIS_A239617_H1.wC_176.length := by
                  change n - 2821 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2821 _ OEIS_A239617_H1.checkC_176 (n - 2821) hlen
                rw [show 2821 + (n - 2821) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
        · by_cases h_177_187 : n ≤ 2932
          · by_cases h_177_182 : n ≤ 2884
            · by_cases h_177_179 : n ≤ 2868
              · by_cases h_177_178 : n ≤ 2852
                · have hlen : n - 2837 < OEIS_A239617_H1.wC_177.length := by
                    change n - 2837 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2837 _ OEIS_A239617_H1.checkC_177 (n - 2837) hlen
                  rw [show 2837 + (n - 2837) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2853 < OEIS_A239617_H1.wC_178.length := by
                    change n - 2853 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2853 _ OEIS_A239617_H1.checkC_178 (n - 2853) hlen
                  rw [show 2853 + (n - 2853) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2869 < OEIS_A239617_H1.wC_179.length := by
                  change n - 2869 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2869 _ OEIS_A239617_H1.checkC_179 (n - 2869) hlen
                rw [show 2869 + (n - 2869) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_180_182 : n ≤ 2916
              · by_cases h_180_181 : n ≤ 2900
                · have hlen : n - 2885 < OEIS_A239617_H1.wC_180.length := by
                    change n - 2885 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2885 _ OEIS_A239617_H1.checkC_180 (n - 2885) hlen
                  rw [show 2885 + (n - 2885) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2901 < OEIS_A239617_H1.wC_181.length := by
                    change n - 2901 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2901 _ OEIS_A239617_H1.checkC_181 (n - 2901) hlen
                  rw [show 2901 + (n - 2901) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2917 < OEIS_A239617_H1.wC_182.length := by
                  change n - 2917 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2917 _ OEIS_A239617_H1.checkC_182 (n - 2917) hlen
                rw [show 2917 + (n - 2917) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
          · by_cases h_183_187 : n ≤ 2980
            · by_cases h_183_185 : n ≤ 2964
              · by_cases h_183_184 : n ≤ 2948
                · have hlen : n - 2933 < OEIS_A239617_H1.wC_183.length := by
                    change n - 2933 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2933 _ OEIS_A239617_H1.checkC_183 (n - 2933) hlen
                  rw [show 2933 + (n - 2933) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
                · have hlen : n - 2949 < OEIS_A239617_H1.wC_184.length := by
                    change n - 2949 < 16; omega
                  have hchk := OEIS_A239617_H1.checkBlk_sound 2949 _ OEIS_A239617_H1.checkC_184 (n - 2949) hlen
                  rw [show 2949 + (n - 2949) = n by omega] at hchk
                  exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2965 < OEIS_A239617_H1.wC_185.length := by
                  change n - 2965 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2965 _ OEIS_A239617_H1.checkC_185 (n - 2965) hlen
                rw [show 2965 + (n - 2965) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
            · by_cases h_186_187 : n ≤ 2996
              · have hlen : n - 2981 < OEIS_A239617_H1.wC_186.length := by
                  change n - 2981 < 16; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2981 _ OEIS_A239617_H1.checkC_186 (n - 2981) hlen
                rw [show 2981 + (n - 2981) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
              · have hlen : n - 2997 < OEIS_A239617_H1.wC_187.length := by
                  change n - 2997 < 4; omega
                have hchk := OEIS_A239617_H1.checkBlk_sound 2997 _ OEIS_A239617_H1.checkC_187 (n - 2997) hlen
                rw [show 2997 + (n - 2997) = n by omega] at hchk
                exact OEIS_A239617_H1.checkWit_sound hchk
