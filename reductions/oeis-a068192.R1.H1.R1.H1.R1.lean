import OMAReductions.R_oeis_a068192_R1_H1_R1
import Mathlib

/-!
Validate the reported gaps for the first 500 terms of A068192 by finite arithmetic.
The kernel checks that all 500 reported gaps are prime and checks each transition
through index 17. Each remaining transition asks for primality of the specified
predecessor and compositeness of all odd intervening candidates. Even candidates
cannot be prime above the proposed predecessor. The validated transitions recover
the original strict predecessor operation and its cumulative product.
-/

-- Source: https://oeis.org/A068192/b068192.txt
-- Source: @dreadloop's reduction, https://github.com/lefttosolve2/open-math-agents/pull/246283

namespace OMA.R_oeis_a068192_R1_H1_R1_H1_R1

open OMA.S_oeis_a068192

/-- The first 500 reported gaps, starting with the initial term at index zero. -/
private def gaps : Array ℕ := #[
  2, 3, 5, 7, 11, 13, 17, 19, 31, 29, 23, 41, 43, 37, 89, 59,
  53, 67, 79, 71, 137, 109, 239, 167, 199, 47, 83, 97, 61, 373, 101, 179,
  193, 131, 151, 73, 263, 593, 139, 113, 157, 103, 241, 181, 397, 233, 617, 311,
  191, 229, 271, 269, 127, 223, 331, 337, 211, 163, 431, 443, 313, 1013, 563, 107,
  389, 349, 347, 307, 727, 641, 359, 409, 797, 547, 379, 683, 857, 653, 631, 1187,
  977, 809, 277, 251, 461, 449, 227, 613, 257, 701, 293, 607, 1361, 479, 859, 149,
  739, 499, 1277, 719, 1103, 557, 991, 751, 173, 1571, 1459, 281, 541, 523, 599, 887,
  619, 1217, 601, 587, 439, 761, 827, 2269, 3023, 571, 419, 463, 1151, 877, 881, 853,
  1303, 823, 1531, 503, 821, 1831, 839, 947, 457, 1163, 1723, 1049, 997, 863, 4211, 1871,
  1789, 677, 2819, 521, 1877, 1097, 1019, 317, 691, 1009, 647, 733, 1031, 673, 367, 937,
  1117, 1471, 1783, 401, 569, 1381, 1201, 2729, 353, 4591, 1231, 883, 1123, 829, 1499, 2339,
  3719, 953, 1613, 4217, 661, 487, 383, 1709, 1367, 1283, 1549, 1373, 3257, 4861, 1237, 421,
  3359, 1483, 1979, 433, 1847, 2909, 2963, 1051, 1669, 1259, 1523, 2441, 1597, 787, 1327, 1867,
  2957, 1553, 911, 2143, 1693, 941, 1811, 1777, 2393, 1489, 659, 1039, 1399, 2531, 1409, 1747,
  1699, 577, 929, 769, 2927, 2411, 1759, 1291, 2371, 2437, 1193, 1987, 3581, 1229, 709, 2029,
  1091, 1583, 1889, 3371, 2543, 1933, 4817, 1321, 1033, 2213, 1879, 4273, 3533, 491, 1087, 2843,
  3331, 4139, 1279, 1913, 2017, 2311, 3499, 8999, 1753, 197, 1487, 983, 1801, 2153, 3067, 967,
  2089, 467, 6863, 1873, 1181, 2857, 8461, 2237, 971, 3203, 2389, 1823, 1301, 2251, 3079, 1433,
  1307, 1543, 5689, 3089, 2347, 907, 4987, 1063, 3517, 2659, 2383, 3119, 2293, 1993, 3319, 1223,
  1973, 1697, 2593, 2677, 1619, 4639, 1733, 5281, 2083, 3061, 1021, 4649, 3011, 4547, 4157, 1949,
  7507, 2797, 4027, 3329, 2879, 1069, 2161, 2647, 2131, 1637, 3389, 1657, 2791, 4111, 5569, 5843,
  2447, 3863, 3229, 1901, 3583, 1423, 743, 4943, 1129, 5309, 3767, 7963, 2711, 2113, 2399, 3259,
  3881, 1109, 1093, 3853, 3761, 4651, 1447, 1439, 7187, 811, 1249, 8039, 3169, 3821, 3109, 1787,
  3671, 7603, 3697, 3407, 1621, 2671, 6217, 4973, 2141, 4253, 4337, 5099, 2707, 3593, 1493, 2741,
  2521, 2633, 3947, 2731, 3793, 5441, 2287, 4787, 4271, 4259, 8237, 3607, 2887, 9623, 4483, 5039,
  2999, 2851, 3347, 1601, 2357, 2917, 4967, 7001, 5801, 6121, 5333, 6101, 2753, 5867, 2377, 5981,
  283, 2971, 2683, 2069, 2969, 1427, 4159, 3343, 2243, 1297, 6197, 2689, 4339, 4057, 6067, 4177,
  6451, 2539, 1511, 8419, 3217, 6269, 7529, 509, 4789, 1741, 2267, 2273, 4231, 4003, 2221, 6199,
  8933, 6449, 6779, 7757, 4519, 11393, 1997, 1951, 643, 2551, 6553, 7393, 3911, 6421, 3187, 14549,
  3121, 4013, 2897, 2087, 4933, 4673, 6763, 6701, 5279, 3643, 4397, 2011, 2081, 11437, 3049, 3889,
  2063, 4663, 5987, 4793, 3463, 7741, 3677, 9629, 3631, 17189, 2657, 2579, 2333, 3617, 4583, 9293,
  2713, 5737, 8573, 2423
]

private def gap (n : ℕ) : ℕ := gaps[n]?.getD 0

/-- The running product after the reported gap at index `n` has been inserted. -/
private def state : ℕ → ℕ
  | 0 => 8
  | n + 1 => state n * gap (n + 1)

/-- The proposed prime predecessor for the next gap. -/
private def predecessor (n : ℕ) : ℕ := state n - gap (n + 1)

private theorem gap_zero : gap 0 = 2 := by decide +kernel

private theorem state_eq_prod (n : ℕ) :
    state n = 4 * ∏ i : Fin (n + 1), gap i.val := by
  induction n with
  | zero => simp [state, gap_zero]
  | succ n ih =>
    rw [state, Fin.prod_univ_castSucc, ← mul_assoc]
    change state n * gap (n + 1) = (4 * ∏ i : Fin (n + 1), gap i.val) * gap (n + 1)
    rw [ih]

private def primes139 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private theorem smallDivisor : ∀ m : ℕ, 2 ≤ m → m ≤ 141 → ∃ q ∈ primes139, q ∣ m := by
  decide +kernel

private def smallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p ≤ 20000) && primes139.all (fun q => p == q || p % q != 0)

private theorem smallPrime_sound (p : ℕ) (h : smallPrime p = true) : p.Prime := by
  simp only [smallPrime, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at h
  obtain ⟨hp2, hpBound, htest⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hp2, ?_⟩
  intro m hm hmsqrt hmp
  have hmsq := Nat.le_sqrt.mp hmsqrt
  have hmBound : m ≤ 141 := by
    by_contra! hgt
    have : 142 * 142 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨q, hq, hqm⟩ := smallDivisor m hm hmBound
  have hqle := Nat.le_of_dvd (by omega : 0 < m) hqm
  have hmLt : m < p := by
    have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  rcases htest q hq with hEq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd (hqm.trans hmp))

set_option maxRecDepth 12000 in
private theorem gapsPrime : gaps.toList.all smallPrime = true := by
  decide +kernel

private theorem gapPrime (n : ℕ) (hn : n < 500) : (gap n).Prime := by
  have hn' : n < gaps.size := (show gaps.size = 500 by decide +kernel) ▸ hn
  rw [gap, Array.getElem?_eq_getElem hn', Option.getD_some]
  exact smallPrime_sound _ (List.all_eq_true.mp gapsPrime _ (Array.getElem_mem_toList hn'))

private theorem state_even (n : ℕ) : Even (state n) := by
  induction n with
  | zero => exact ⟨4, rfl⟩
  | succ n ih => exact ih.mul_right _

private theorem state_ge (n : ℕ) (hn : n < 500) : 8 ≤ state n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hg := (gapPrime (n + 1) hn).pos
    have hs := Nat.mul_le_mul_left (state n) (show 1 ≤ gap (n + 1) by omega)
    rw [state]
    exact (ih (by omega)).trans (by simpa only [Nat.mul_one] using hs)

/-- No odd candidate strictly above `predecessor n` is prime. Away from the
initial block, this is a bounded compositeness check on the reported data. -/
private def NoOddIntervening (n : ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k < gap (n + 1) → k % 2 = 1 → ¬ (state n - k).Prime

private theorem predecessor_eq (n : ℕ) (hn : n + 1 < 500)
    (hp : (predecessor n).Prime) (h : NoOddIntervening n) :
    prevPrime (state n - 1) = predecessor n := by
  have hs := state_ge n (by omega)
  have hg := (gapPrime (n + 1) hn).two_le
  have hpos := hp.pos
  have hp_lt : predecessor n < state n - 1 := by unfold predecessor at *; omega
  let s : Set ℕ := {q | q < state n - 1 ∧ q.Prime}
  have hmem : predecessor n ∈ s := ⟨hp_lt, hp⟩
  change sSup s = predecessor n
  apply le_antisymm
  · apply csSup_le ⟨_, hmem⟩
    intro q hq
    change q < state n - 1 ∧ q.Prime at hq
    by_contra! hgt
    obtain htwo | hodd := hq.2.eq_two_or_odd
    · have := hp.two_le
      omega
    · obtain ⟨v, hv⟩ := state_even n
      have he : (state n - q) % 2 = 1 := by omega
      have hk : state n - q < gap (n + 1) := by unfold predecessor at hgt; omega
      have hq' : state n - (state n - q) = q := by omega
      exact h (state n - q) (by omega) hk he (by rw [hq']; exact hq.2)
  · exact le_csSup ⟨state n, fun _ hq => (show _ < state n - 1 from hq.1).le.trans (Nat.sub_le _ _)⟩ hmem

private theorem aSeq_eq_gap
    (verify : ∀ n : ℕ, n + 1 < 500 → (predecessor n).Prime ∧ NoOddIntervening n) :
    ∀ n : ℕ, n < 500 → aSeq n = gap n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => simpa only [aSeq] using gap_zero.symm
    | succ n =>
      have hh : (∏ i : Fin (n + 1), aSeq i.val) = ∏ i : Fin (n + 1), gap i.val := by
        exact Finset.prod_congr rfl fun i _ => ih i.val i.isLt (by omega)
      have hs := (verify n hn).1.pos
      simp only [aSeq, hh, ← state_eq_prod, predecessor_eq n hn (verify n hn).1 (verify n hn).2]
      unfold predecessor at *
      omega

private def powMod (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m else
      let b := powMod m a fuel (e / 2)
      if e % 2 = 0 then b * b % m else b * b * a % m

private theorem powMod_cast (m a fuel e : ℕ) (he : e < 2 ^ fuel) :
    (powMod m a fuel e : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [powMod, ZMod.natCast_mod]
  | succ fuel ih =>
    have hd : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    rw [powMod]
    split_ifs with hZero hEven
    · subst e
      simp [ZMod.natCast_mod]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ hd, ← pow_add]
      congr 1
      omega
    · rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ hd, ← pow_add, ← pow_succ]
      congr 1
      omega

private theorem powMod_lt {m a fuel e : ℕ} (hm : 0 < m) : powMod m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel => rw [powMod]; split_ifs <;> exact Nat.mod_lt _ hm

private def modPower (m a e : ℕ) : ℕ := powMod m a 96 e

private theorem prime_mem_of_dvd_product {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (hps : ∀ q ∈ ps, q.Prime) (hd : p ∣ ps.prod) : p ∈ ps := by
  induction ps with
  | nil => simp [hp.ne_one] at hd
  | cons q qs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hps q (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hps r (by simp [hr])) hd))

private theorem checkLucas {p a : ℕ} {ps : List ℕ} (hp : 1 < p)
    (hsize : p < 2 ^ 96) (hprod : ps.prod = p - 1) (hprimes : ∀ q ∈ ps, q.Prime)
    (hroot : modPower p a (p - 1) = 1)
    (hnot : ∀ q ∈ ps, modPower p a ((p - 1) / q) ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← powMod_cast p a 96 _ (by omega), show powMod p a 96 (p - 1) = 1 from hroot, Nat.cast_one]
  · intro q hq hdiv
    rw [← hprod] at hdiv
    have hmem := prime_mem_of_dvd_product hq ps hprimes hdiv
    rw [← powMod_cast p a 96 _ ((Nat.div_le_self ..).trans_lt (by omega))]
    intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (powMod_lt (by omega)), ZMod.val_one] at hval
    exact hnot q hmem hval

private theorem prime101 : Nat.Prime 101 := by
  apply checkLucas (a := 2) (ps := [2, 2, 5, 5])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime103 : Nat.Prime 103 := by
  apply checkLucas (a := 5) (ps := [2, 3, 17])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime107 : Nat.Prime 107 := by
  apply checkLucas (a := 2) (ps := [2, 53])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime113 : Nat.Prime 113 := by
  apply checkLucas (a := 3) (ps := [2, 2, 2, 2, 7])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime127 : Nat.Prime 127 := by
  apply checkLucas (a := 3) (ps := [2, 3, 3, 7])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime173 : Nat.Prime 173 := by
  apply checkLucas (a := 2) (ps := [2, 2, 43])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime181 : Nat.Prime 181 := by
  apply checkLucas (a := 2) (ps := [2, 2, 3, 3, 5])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime199 : Nat.Prime 199 := by
  apply checkLucas (a := 3) (ps := [2, 3, 3, 11])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime257 : Nat.Prime 257 := by
  apply checkLucas (a := 3) (ps := [2, 2, 2, 2, 2, 2, 2, 2])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime283 : Nat.Prime 283 := by
  apply checkLucas (a := 3) (ps := [2, 3, 47])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime307 : Nat.Prime 307 := by
  apply checkLucas (a := 5) (ps := [2, 3, 3, 17])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime311 : Nat.Prime 311 := by
  apply checkLucas (a := 17) (ps := [2, 5, 31])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime349 : Nat.Prime 349 := by
  apply checkLucas (a := 2) (ps := [2, 2, 3, 29])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime431 : Nat.Prime 431 := by
  apply checkLucas (a := 7) (ps := [2, 5, 43])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime433 : Nat.Prime 433 := by
  apply checkLucas (a := 5) (ps := [2, 2, 2, 2, 3, 3, 3])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime457 : Nat.Prime 457 := by
  apply checkLucas (a := 13) (ps := [2, 2, 2, 3, 19])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime541 : Nat.Prime 541 := by
  apply checkLucas (a := 2) (ps := [2, 2, 3, 3, 3, 5])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime569 : Nat.Prime 569 := by
  apply checkLucas (a := 3) (ps := [2, 2, 2, 71])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime659 : Nat.Prime 659 := by
  apply checkLucas (a := 2) (ps := [2, 7, 47])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime739 : Nat.Prime 739 := by
  apply checkLucas (a := 3) (ps := [2, 3, 3, 41])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime797 : Nat.Prime 797 := by
  apply checkLucas (a := 2) (ps := [2, 2, 199])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime199
  · decide +kernel
  · decide +kernel

private theorem prime829 : Nat.Prime 829 := by
  apply checkLucas (a := 2) (ps := [2, 2, 3, 3, 23])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime937 : Nat.Prime 937 := by
  apply checkLucas (a := 5) (ps := [2, 2, 2, 3, 3, 13])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime1021 : Nat.Prime 1021 := by
  apply checkLucas (a := 10) (ps := [2, 2, 3, 5, 17])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime1597 : Nat.Prime 1597 := by
  apply checkLucas (a := 11) (ps := [2, 2, 3, 7, 19])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime1699 : Nat.Prime 1699 := by
  apply checkLucas (a := 3) (ps := [2, 3, 283])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime283
  · decide +kernel
  · decide +kernel

private theorem prime1747 : Nat.Prime 1747 := by
  apply checkLucas (a := 2) (ps := [2, 3, 3, 97])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime2287 : Nat.Prime 2287 := by
  apply checkLucas (a := 19) (ps := [2, 3, 3, 127])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime127
  · decide +kernel
  · decide +kernel

private theorem prime5623 : Nat.Prime 5623 := by
  apply checkLucas (a := 5) (ps := [2, 3, 937])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime937
  · decide +kernel
  · decide +kernel

private theorem prime9227 : Nat.Prime 9227 := by
  apply checkLucas (a := 2) (ps := [2, 7, 659])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime659
  · decide +kernel
  · decide +kernel

private theorem prime13723 : Nat.Prime 13723 := by
  apply checkLucas (a := 2) (ps := [2, 3, 2287])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime2287
  · decide +kernel
  · decide +kernel

private theorem prime13873 : Nat.Prime 13873 := by
  apply checkLucas (a := 5) (ps := [2, 2, 2, 2, 3, 17, 17])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime14723 : Nat.Prime 14723 := by
  apply checkLucas (a := 2) (ps := [2, 17, 433])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime433
  · decide +kernel
  · decide +kernel

private theorem prime17041 : Nat.Prime 17041 := by
  apply checkLucas (a := 7) (ps := [2, 2, 2, 2, 3, 5, 71])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime26713 : Nat.Prime 26713 := by
  apply checkLucas (a := 10) (ps := [2, 2, 2, 3, 3, 7, 53])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime33223 : Nat.Prime 33223 := by
  apply checkLucas (a := 10) (ps := [2, 3, 7, 7, 113])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime113
  · decide +kernel
  · decide +kernel

private theorem prime38317 : Nat.Prime 38317 := by
  apply checkLucas (a := 2) (ps := [2, 2, 3, 31, 103])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime103
  · decide +kernel
  · decide +kernel

private theorem prime47911 : Nat.Prime 47911 := by
  apply checkLucas (a := 3) (ps := [2, 3, 5, 1597])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime1597
  · decide +kernel
  · decide +kernel

private theorem prime56393 : Nat.Prime 56393 := by
  apply checkLucas (a := 3) (ps := [2, 2, 2, 7, 19, 53])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime102101 : Nat.Prime 102101 := by
  apply checkLucas (a := 2) (ps := [2, 2, 5, 5, 1021])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime1021
  · decide +kernel
  · decide +kernel

private theorem prime112787 : Nat.Prime 112787 := by
  apply checkLucas (a := 2) (ps := [2, 56393])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · exact prime56393
  · decide +kernel
  · decide +kernel

private theorem prime120103 : Nat.Prime 120103 := by
  apply checkLucas (a := 3) (ps := [2, 3, 37, 541])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime541
  · decide +kernel
  · decide +kernel

private theorem prime125641 : Nat.Prime 125641 := by
  apply checkLucas (a := 11) (ps := [2, 2, 2, 3, 3, 5, 349])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime349
  · decide +kernel
  · decide +kernel

private theorem prime138731 : Nat.Prime 138731 := by
  apply checkLucas (a := 6) (ps := [2, 5, 13873])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime13873
  · decide +kernel
  · decide +kernel

private theorem prime574933 : Nat.Prime 574933 := by
  apply checkLucas (a := 2) (ps := [2, 2, 3, 47911])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime47911
  · decide +kernel
  · decide +kernel

private theorem prime1406857 : Nat.Prime 1406857 := by
  apply checkLucas (a := 5) (ps := [2, 2, 2, 3, 11, 73, 73])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime2042021 : Nat.Prime 2042021 := by
  apply checkLucas (a := 2) (ps := [2, 2, 5, 102101])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime102101
  · decide +kernel
  · decide +kernel

private theorem prime7359461 : Nat.Prime 7359461 := by
  apply checkLucas (a := 2) (ps := [2, 2, 5, 19, 107, 181])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime107
    · exact prime181
  · decide +kernel
  · decide +kernel

private theorem prime10975541 : Nat.Prime 10975541 := by
  apply checkLucas (a := 2) (ps := [2, 2, 5, 17, 19, 1699])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime1699
  · decide +kernel
  · decide +kernel

private theorem prime13456823 : Nat.Prime 13456823 := by
  apply checkLucas (a := 5) (ps := [2, 457, 14723])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · exact prime457
    · exact prime14723
  · decide +kernel
  · decide +kernel

private theorem prime38798729 : Nat.Prime 38798729 := by
  apply checkLucas (a := 3) (ps := [2, 2, 2, 43, 112787])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime112787
  · decide +kernel
  · decide +kernel

private theorem prime220169483 : Nat.Prime 220169483 := by
  apply checkLucas (a := 2) (ps := [2, 13, 13, 17, 38317])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime38317
  · decide +kernel
  · decide +kernel

private theorem prime937946857 : Nat.Prime 937946857 := by
  apply checkLucas (a := 5) (ps := [2, 2, 2, 3, 7, 11, 19, 26713])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime26713
  · decide +kernel
  · decide +kernel

private theorem prime1202761531 : Nat.Prime 1202761531 := by
  apply checkLucas (a := 2) (ps := [2, 3, 3, 5, 101, 307, 431])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime101
    · exact prime307
    · exact prime431
  · decide +kernel
  · decide +kernel

private theorem prime15700524121 : Nat.Prime 15700524121 := by
  apply checkLucas (a := 19) (ps := [2, 2, 2, 3, 3, 5, 31, 1406857])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime1406857
  · decide +kernel
  · decide +kernel

private theorem prime34880085217 : Nat.Prime 34880085217 := by
  apply checkLucas (a := 5) (ps := [2, 2, 2, 2, 2, 3, 3, 3, 3, 13456823])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime13456823
  · decide +kernel
  · decide +kernel

private theorem prime617826855097 : Nat.Prime 617826855097 := by
  apply checkLucas (a := 15) (ps := [2, 2, 2, 3, 3, 11, 5623, 138731])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime5623
    · exact prime138731
  · decide +kernel
  · decide +kernel

private theorem prime802241960479 : Nat.Prime 802241960479 := by
  apply checkLucas (a := 6) (ps := [2, 3, 7, 33223, 574933])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime33223
    · exact prime574933
  · decide +kernel
  · decide +kernel

private theorem prime6787424815393 : Nat.Prime 6787424815393 := by
  apply checkLucas (a := 7) (ps := [2, 2, 2, 2, 2, 3, 13, 739, 7359461])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime739
    · exact prime7359461
  · decide +kernel
  · decide +kernel

private theorem prime32891920381277 : Nat.Prime 32891920381277 := by
  apply checkLucas (a := 2) (ps := [2, 2, 11, 797, 937946857])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime797
    · exact prime937946857
  · decide +kernel
  · decide +kernel

private theorem prime1414352576396723 : Nat.Prime 1414352576396723 := by
  apply checkLucas (a := 2) (ps := [2, 19, 199, 17041, 10975541])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime199
    · exact prime17041
    · exact prime10975541
  · decide +kernel
  · decide +kernel

private theorem prime10827041726177987 : Nat.Prime 10827041726177987 := by
  apply checkLucas (a := 2) (ps := [2, 173, 311, 457, 220169483])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · exact prime173
    · exact prime311
    · exact prime457
    · exact prime220169483
  · decide +kernel
  · decide +kernel

private theorem prime52331045326680031 : Nat.Prime 52331045326680031 := by
  apply checkLucas (a := 3) (ps := [2, 3, 5, 257, 6787424815393])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime257
    · exact prime6787424815393
  · decide +kernel
  · decide +kernel

private theorem prime4657463034074530621 : Nat.Prime 4657463034074530621 := by
  apply checkLucas (a := 2) (ps := [2, 2, 3, 5, 125641, 617826855097])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime125641
    · exact prime617826855097
  · decide +kernel
  · decide +kernel

private theorem prime45798386501732885011 : Nat.Prime 45798386501732885011 := by
  apply checkLucas (a := 2) (ps := [2, 3, 3, 5, 47, 10827041726177987])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime10827041726177987
  · decide +kernel
  · decide +kernel

private theorem prime274790319010397310067 : Nat.Prime 274790319010397310067 := by
  apply checkLucas (a := 2) (ps := [2, 3, 45798386501732885011])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime45798386501732885011
  · decide +kernel
  · decide +kernel

private theorem prime14563886907551057436293 : Nat.Prime 14563886907551057436293 := by
  apply checkLucas (a := 2) (ps := [2, 2, 17, 569, 1747, 13723, 15700524121])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime569
    · exact prime1747
    · exact prime13723
    · exact prime15700524121
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
private theorem initialPrimes (n : ℕ) (hn : n < 17) : (predecessor n).Prime := by
  interval_cases n
  · change Nat.Prime 5; decide +kernel
  · change Nat.Prime 19; decide +kernel
  · exact prime113
  · exact prime829
  · exact prime9227
  · exact prime120103
  · exact prime2042021
  · exact prime38798729
  · exact prime1202761531
  · exact prime34880085217
  · exact prime802241960479
  · exact prime32891920381277
  · exact prime1414352576396723
  · exact prime52331045326680031
  · exact prime4657463034074530621
  · exact prime274790319010397310067
  · exact prime14563886907551057436293

private theorem not_prime_of_fermat {p : ℕ} (hp : 2 < p) (hsize : p < 2 ^ 96)
    (h : modPower p 2 (p - 1) ≠ 1) : ¬ p.Prime := by
  intro hprime
  have : Fact p.Prime := ⟨hprime⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hne : (2 : ZMod p) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod p) ≠ 0
    exact fun hz => (not_le_of_gt hp) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  have hpow := ZMod.pow_card_sub_one_eq_one hne
  have hcast := (powMod_cast p 2 96 (p - 1) (by omega)).trans hpow
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (powMod_lt (by omega)), ZMod.val_one] at hval
  exact h hval

private def checkOffset (n k : ℕ) : Bool :=
  decide (k < 2 ∨ k % 2 ≠ 1) ||
    (let p := state n - k
     decide (2 < p ∧ p < 2 ^ 96) && modPower p 2 (p - 1) != 1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedOffsets :
    (List.range 17).all (fun n => (List.range (gap (n + 1))).all (checkOffset n)) = true := by
  decide +kernel

private theorem initialOffsets (n : ℕ) (hn : n < 17) : NoOddIntervening n := by
  intro k hk hk' hkOdd
  have h := List.all_eq_true.mp (List.all_eq_true.mp checkedOffsets n (List.mem_range.mpr hn)) k
    (List.mem_range.mpr hk')
  simp only [checkOffset, not_lt.mpr hk, ne_eq, hkOdd, not_true_eq_false, or_self,
    decide_false, Bool.false_or, Bool.and_eq_true_iff, decide_eq_true_eq, bne_iff_ne] at h
  exact not_prime_of_fermat h.1.1 h.1.2 h.2

/-- An exact row of the finite certificate: the proposed predecessor is prime,
 and every odd candidate between it and the strict upper endpoint is composite. -/
private def ValidRow (n : ℕ) : Prop := (predecessor n).Prime ∧ NoOddIntervening n

/-- First unchecked block of transition rows, building on the kernel-certified prefix. -/
def H1 : Prop := ∀ n : ℕ, 17 ≤ n → n < 322 → ValidRow n

/-- Second block of transition rows. -/
def H2 : Prop := ∀ n : ℕ, 322 ≤ n → n < 399 → ValidRow n

/-- Third block of transition rows. -/
def H3 : Prop := ∀ n : ℕ, 399 ≤ n → n < 452 → ValidRow n

/-- Final block, ending at the transition to the term at index 499. -/
def H4 : Prop := ∀ n : ℕ, 452 ≤ n → n < 499 → ValidRow n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a068192_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn
  have hr : ∀ m : ℕ, m + 1 < 500 → ValidRow m := by
    intro m hm
    by_cases hb0 : m < 17
    · exact ⟨initialPrimes m hb0, initialOffsets m hb0⟩
    by_cases hb1 : m < 322
    · exact h1 m (by omega) hb1
    by_cases hb2 : m < 399
    · exact h2 m (by omega) hb2
    by_cases hb3 : m < 452
    · exact h3 m (by omega) hb3
    exact h4 m (by omega) (by omega)
  rw [aSeq_eq_gap hr n hn]
  exact gapPrime n hn

end OMA.R_oeis_a068192_R1_H1_R1_H1_R1
