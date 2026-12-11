import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Open Frontier Layer-2 Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R1.H3.R1.v3.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1.H1
-- FormalConjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Layer-2 Child Reduction (`H3.R1.v3.H1.R1`, Ladder 1 `[2^17, 2^34)` and
`[2^17, 2^68)` Prime-Power Closure):
Unconditional pure-kernel elimination of the entire bottom `[2 ^ 17, 2 ^ 68)` corridor inside
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1.H1` (`131072 <= k`, `n + k <= m < 324 * k`,
`m < 30 * k ∨ m < 2 ^ 220`), reducing it to two clean disjoint residual branches:
1. `H1`: bounded-`m` residual (`2 ^ 68 <= m < 2 ^ 220`) with `131072 <= k`, `n + k <= m < 324 * k`.
2. `H2`: large-`m`, small-ratio residual (`2 ^ 220 <= m`, `m < 30 * k`) with `131072 <= k`, `n + k <= m`.

Proof architecture (all helpers private, pure-kernel `decide` verification):
1. Pure-`Nat` 16-primorial GCD primality certifier up to `4603 ^ 2 = 21187609`
   (`fastIsPrime21M_sound`), verified in 58 `checkRange` chunks of `<= 80` elements with
   balanced binary dispatch.
2. Fuel-based base-2 one-step Pocklington primality certifier (`checkPocklington2_sound`)
   covering all `4359` Ladder 1 primes in `[21187609, 17190926437]`.
3. Single-pass deficit-encoded prime-ladder engine (`D = 650`, `7701` primes across
   `[2 ^ 17, 17190926437] > [2 ^ 17, 2 ^ 34)` in `67` small chunks of `<= 50` primes and
   `175` Pocklington chunks of `<= 25` primes, assembled via balanced binary dispatch across
   `16` blocks).
4. Prime-power lift (`r in {1, 2}`) lifting `[2 ^ 17, 2 ^ 34)` to `[2 ^ 17, 2 ^ 68)` with
   exact ratio bound `324 * 651 ^ 2 <= 325 * 650 ^ 2`, yielding a prime power `p ^ r in (m, m + k]`
   whenever `131072 <= k`, `n + k <= m < 324 * k`, and `m < 2 ^ 68`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1

-- =============================================================================
-- SECTION 1: PURE-NAT PRIMORIAL-GCD PRIMALITY CERTIFIER UP TO 4603^2 = 21187609
-- =============================================================================

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | h :: t => (h == x) || memNat x t

private theorem memNat_sound {x : ℕ} : ∀ {L : List ℕ}, memNat x L = true → x ∈ L := by
  intro L
  induction L with
  | nil =>
      intro h
      simp [memNat] at h
  | cons a t ih =>
      intro h
      simp only [memNat, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | ht
      · exact List.Mem.head t
      · exact List.Mem.tail a (ih ht)

private def allNotDvd (q : ℕ) : List ℕ → Bool
  | [] => true
  | d :: t => (q % d != 0) && allNotDvd q t

private theorem allNotDvd_sound {q : ℕ} :
    ∀ {L : List ℕ}, allNotDvd q L = true → ∀ d ∈ L, ¬ (d ∣ q) := by
  intro L
  induction L with
  | nil =>
      intro _ d hd
      cases hd
  | cons a t ih =>
      intro h d hd
      simp only [allNotDvd, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      cases hd with
      | head =>
          intro hdvd
          exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      | tail _ hmem =>
          exact ih h.2 d hmem

private theorem allNotDvd_of_prime {q : ℕ} (hq : q.Prime) :
    ∀ (L : List ℕ), (∀ d ∈ L, 1 < d ∧ d < q) → allNotDvd q L = true := by
  intro L
  induction L with
  | nil =>
      intro _
      rfl
  | cons d t ih =>
      intro hL
      have hd := hL d (List.Mem.head t)
      have hndvd : ¬ (d ∣ q) := by
        intro hdvd
        rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
      have hmod : q % d ≠ 0 := by
        intro h0
        exact hndvd (Nat.dvd_of_mod_eq_zero h0)
      simp only [allNotDvd, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hmod, ih (fun x hx => hL x (List.Mem.tail d hx))⟩

private def checkRange (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => f (lo + len) && checkRange f lo len

private theorem checkRange_sound (f : ℕ → Bool) (lo : ℕ) :
    ∀ (len : ℕ), checkRange f lo len = true → ∀ n, lo ≤ n → n < lo + len → f n = true := by
  intro len
  induction len with
  | zero =>
      intro _ n hlo hhi
      omega
  | succ k ih =>
      intro h n hlo hhi
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hEq : n = lo + k
      · subst hEq
        exact h.1
      · exact ih h.2 n hlo (by omega)

private theorem minFac_mul_self_le {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ p.Prime) :
    p.minFac * p.minFac ≤ p := by
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hmul : p / q * q = p := Nat.div_mul_cancel hq_dvd
  have hdiv2 : 2 ≤ p / q := by
    by_cases h0 : p / q = 0
    · rw [h0, zero_mul] at hmul
      omega
    · by_cases h1 : p / q = 1
      · rw [h1, one_mul] at hmul
        exact absurd (hmul ▸ hq_prime) hnp
      · match h : p / q with
        | 0 => exact absurd h h0
        | 1 => exact absurd h h1
        | _ + 2 => exact Nat.le_add_left 2 _
  have hdiv_dvd : p / q ∣ p := ⟨q, hmul.symm⟩
  have hq_le : q ≤ p / q := Nat.minFac_le_of_dvd hdiv2 hdiv_dvd
  have hsq : q * q ≤ p / q * q := Nat.mul_le_mul_right q hq_le
  simpa [hmul] using hsq

private def primesLt11 : List ℕ :=
  [2, 3, 5, 7]

private theorem primesLt11_prime : ∀ p ∈ primesLt11, p.Prime := by
  decide

private def primesLt11CheckFn (n : ℕ) : Bool :=
  if 2 ≤ n then
    if memNat n [2, 3] || allNotDvd n [2, 3] then
      memNat n primesLt11
    else
      true
  else
    true

private theorem primesLt11_cover_ok : checkRange primesLt11CheckFn 0 11 = true := by
  decide

private theorem prime_lt_11_mem {q : ℕ} (hq : q.Prime) (hlt : q < 11) :
    q ∈ primesLt11 := by
  have hok := checkRange_sound primesLt11CheckFn 0 11 primesLt11_cover_ok q (Nat.zero_le q) hlt
  have h2 : 2 ≤ q := hq.two_le
  have hpass : (memNat q [2, 3] || allNotDvd q [2, 3]) = true := by
    rw [Bool.or_eq_true]
    by_cases hle3 : q ≤ 3
    · left
      have hq23 : q = 2 ∨ q = 3 := by omega
      rcases hq23 with rfl | rfl <;> decide
    · right
      apply allNotDvd_of_prime hq
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> omega
  unfold primesLt11CheckFn at hok
  rw [if_pos h2, if_pos hpass] at hok
  exact memNat_sound hok

private def primesLt71 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private theorem primesLt71_prime : ∀ p ∈ primesLt71, p.Prime := by
  decide

private def primesLt71CheckFn (n : ℕ) : Bool :=
  if 2 ≤ n then
    if memNat n primesLt11 || allNotDvd n primesLt11 then
      memNat n primesLt71
    else
      true
  else
    true

private theorem primesLt71_cover_ok : checkRange primesLt71CheckFn 0 71 = true := by
  decide

private theorem prime_lt_71_mem {q : ℕ} (hq : q.Prime) (hlt : q < 71) :
    q ∈ primesLt71 := by
  have hok := checkRange_sound primesLt71CheckFn 0 71 primesLt71_cover_ok q (Nat.zero_le q) hlt
  have h2 : 2 ≤ q := hq.two_le
  have hpass : (memNat q primesLt11 || allNotDvd q primesLt11) = true := by
    rw [Bool.or_eq_true]
    by_cases hlt11 : q < 11
    · left
      have hmem := prime_lt_11_mem hq hlt11
      simp only [primesLt11, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> decide
    · right
      apply allNotDvd_of_prime hq
      intro d hd
      have hdp := primesLt11_prime d hd
      have hdlt : d < 11 := by
        simp only [primesLt11, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> omega
      exact ⟨hdp.one_lt, by omega⟩
  unfold primesLt71CheckFn at hok
  rw [if_pos h2, if_pos hpass] at hok
  exact memNat_sound hok
private def primeBlock0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]
private def primeBlock1 : List ℕ := [173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]
private def primeBlock2 : List ℕ := [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643]
private def primeBlock3 : List ℕ := [647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911]
private def primeBlock4 : List ℕ := [919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187]
private def primeBlock5 : List ℕ := [1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481]
private def primeBlock6 : List ℕ := [1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753]
private def primeBlock7 : List ℕ := [1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069]
private def primeBlock8 : List ℕ := [2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371]
private def primeBlock9 : List ℕ := [2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687]
private def primeBlock10 : List ℕ := [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971]
private def primeBlock11 : List ℕ := [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323]
private def primeBlock12 : List ℕ := [3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623]
private def primeBlock13 : List ℕ := [3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931]
private def primeBlock14 : List ℕ := [3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259]
private def primeBlock15 : List ℕ := [4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597]

private def primorial0 : ℕ := primeBlock0.prod
private def primorial1 : ℕ := primeBlock1.prod
private def primorial2 : ℕ := primeBlock2.prod
private def primorial3 : ℕ := primeBlock3.prod
private def primorial4 : ℕ := primeBlock4.prod
private def primorial5 : ℕ := primeBlock5.prod
private def primorial6 : ℕ := primeBlock6.prod
private def primorial7 : ℕ := primeBlock7.prod
private def primorial8 : ℕ := primeBlock8.prod
private def primorial9 : ℕ := primeBlock9.prod
private def primorial10 : ℕ := primeBlock10.prod
private def primorial11 : ℕ := primeBlock11.prod
private def primorial12 : ℕ := primeBlock12.prod
private def primorial13 : ℕ := primeBlock13.prod
private def primorial14 : ℕ := primeBlock14.prod
private def primorial15 : ℕ := primeBlock15.prod

private def primeBlocks4603 : List (List ℕ) :=
  [primeBlock0, primeBlock1, primeBlock2, primeBlock3, primeBlock4, primeBlock5, primeBlock6, primeBlock7, primeBlock8, primeBlock9, primeBlock10, primeBlock11, primeBlock12, primeBlock13, primeBlock14, primeBlock15]

private def primorials4603 : List ℕ :=
  [primorial0, primorial1, primorial2, primorial3, primorial4, primorial5, primorial6, primorial7, primorial8, primorial9, primorial10, primorial11, primorial12, primorial13, primorial14, primorial15]

private theorem primorials4603_eq_map : primorials4603 = primeBlocks4603.map List.prod := by
  rfl

private def anyMemBlocks (q : ℕ) : List (List ℕ) → Bool
  | [] => false
  | b :: rest => memNat q b || anyMemBlocks q rest

private theorem anyMemBlocks_dvd_map_prod {q : ℕ} :
    ∀ {B : List (List ℕ)}, anyMemBlocks q B = true → ∃ P ∈ B.map List.prod, q ∣ P := by
  intro B
  induction B with
  | nil =>
      intro h
      simp [anyMemBlocks] at h
  | cons b rest ih =>
      intro h
      simp only [anyMemBlocks, Bool.or_eq_true] at h
      rcases h with hb | hrest
      · exact ⟨b.prod, List.Mem.head _, List.dvd_prod (memNat_sound hb)⟩
      · obtain ⟨P, hPmem, hPdvd⟩ := ih hrest
        exact ⟨P, List.Mem.tail _ hPmem, hPdvd⟩

private def allCoprime (p : ℕ) : List ℕ → Bool
  | [] => true
  | P :: rest => (Nat.gcd p P == 1) && allCoprime p rest

private theorem allCoprime_sound {p : ℕ} :
    ∀ {L : List ℕ}, allCoprime p L = true → ∀ P ∈ L, Nat.gcd p P = 1 := by
  intro L
  induction L with
  | nil =>
      intro _ P hP
      cases hP
  | cons a t ih =>
      intro h P hP
      simp only [allCoprime, Bool.and_eq_true, beq_iff_eq] at h
      cases hP with
      | head => exact h.1
      | tail _ hmem => exact ih h.2 P hmem

private def primeLt4603CheckFn (q : ℕ) : Bool :=
  if 2 ≤ q then
    if memNat q primesLt71 || allNotDvd q primesLt71 then
      anyMemBlocks q primeBlocks4603
    else
      true
  else
    true
private theorem p4603_c0 : checkRange primeLt4603CheckFn 0 80 = true := by decide
private theorem p4603_c1 : checkRange primeLt4603CheckFn 80 80 = true := by decide
private theorem p4603_c2 : checkRange primeLt4603CheckFn 160 80 = true := by decide
private theorem p4603_c3 : checkRange primeLt4603CheckFn 240 80 = true := by decide
private theorem p4603_c4 : checkRange primeLt4603CheckFn 320 80 = true := by decide
private theorem p4603_c5 : checkRange primeLt4603CheckFn 400 80 = true := by decide
private theorem p4603_c6 : checkRange primeLt4603CheckFn 480 80 = true := by decide
private theorem p4603_c7 : checkRange primeLt4603CheckFn 560 80 = true := by decide
private theorem p4603_c8 : checkRange primeLt4603CheckFn 640 80 = true := by decide
private theorem p4603_c9 : checkRange primeLt4603CheckFn 720 80 = true := by decide
private theorem p4603_c10 : checkRange primeLt4603CheckFn 800 80 = true := by decide
private theorem p4603_c11 : checkRange primeLt4603CheckFn 880 80 = true := by decide
private theorem p4603_c12 : checkRange primeLt4603CheckFn 960 80 = true := by decide
private theorem p4603_c13 : checkRange primeLt4603CheckFn 1040 80 = true := by decide
private theorem p4603_c14 : checkRange primeLt4603CheckFn 1120 80 = true := by decide
private theorem p4603_c15 : checkRange primeLt4603CheckFn 1200 80 = true := by decide
private theorem p4603_c16 : checkRange primeLt4603CheckFn 1280 80 = true := by decide
private theorem p4603_c17 : checkRange primeLt4603CheckFn 1360 80 = true := by decide
private theorem p4603_c18 : checkRange primeLt4603CheckFn 1440 80 = true := by decide
private theorem p4603_c19 : checkRange primeLt4603CheckFn 1520 80 = true := by decide
private theorem p4603_c20 : checkRange primeLt4603CheckFn 1600 80 = true := by decide
private theorem p4603_c21 : checkRange primeLt4603CheckFn 1680 80 = true := by decide
private theorem p4603_c22 : checkRange primeLt4603CheckFn 1760 80 = true := by decide
private theorem p4603_c23 : checkRange primeLt4603CheckFn 1840 80 = true := by decide
private theorem p4603_c24 : checkRange primeLt4603CheckFn 1920 80 = true := by decide
private theorem p4603_c25 : checkRange primeLt4603CheckFn 2000 80 = true := by decide
private theorem p4603_c26 : checkRange primeLt4603CheckFn 2080 80 = true := by decide
private theorem p4603_c27 : checkRange primeLt4603CheckFn 2160 80 = true := by decide
private theorem p4603_c28 : checkRange primeLt4603CheckFn 2240 80 = true := by decide
private theorem p4603_c29 : checkRange primeLt4603CheckFn 2320 80 = true := by decide
private theorem p4603_c30 : checkRange primeLt4603CheckFn 2400 80 = true := by decide
private theorem p4603_c31 : checkRange primeLt4603CheckFn 2480 80 = true := by decide
private theorem p4603_c32 : checkRange primeLt4603CheckFn 2560 80 = true := by decide
private theorem p4603_c33 : checkRange primeLt4603CheckFn 2640 80 = true := by decide
private theorem p4603_c34 : checkRange primeLt4603CheckFn 2720 80 = true := by decide
private theorem p4603_c35 : checkRange primeLt4603CheckFn 2800 80 = true := by decide
private theorem p4603_c36 : checkRange primeLt4603CheckFn 2880 80 = true := by decide
private theorem p4603_c37 : checkRange primeLt4603CheckFn 2960 80 = true := by decide
private theorem p4603_c38 : checkRange primeLt4603CheckFn 3040 80 = true := by decide
private theorem p4603_c39 : checkRange primeLt4603CheckFn 3120 80 = true := by decide
private theorem p4603_c40 : checkRange primeLt4603CheckFn 3200 80 = true := by decide
private theorem p4603_c41 : checkRange primeLt4603CheckFn 3280 80 = true := by decide
private theorem p4603_c42 : checkRange primeLt4603CheckFn 3360 80 = true := by decide
private theorem p4603_c43 : checkRange primeLt4603CheckFn 3440 80 = true := by decide
private theorem p4603_c44 : checkRange primeLt4603CheckFn 3520 80 = true := by decide
private theorem p4603_c45 : checkRange primeLt4603CheckFn 3600 80 = true := by decide
private theorem p4603_c46 : checkRange primeLt4603CheckFn 3680 80 = true := by decide
private theorem p4603_c47 : checkRange primeLt4603CheckFn 3760 80 = true := by decide
private theorem p4603_c48 : checkRange primeLt4603CheckFn 3840 80 = true := by decide
private theorem p4603_c49 : checkRange primeLt4603CheckFn 3920 80 = true := by decide
private theorem p4603_c50 : checkRange primeLt4603CheckFn 4000 80 = true := by decide
private theorem p4603_c51 : checkRange primeLt4603CheckFn 4080 80 = true := by decide
private theorem p4603_c52 : checkRange primeLt4603CheckFn 4160 80 = true := by decide
private theorem p4603_c53 : checkRange primeLt4603CheckFn 4240 80 = true := by decide
private theorem p4603_c54 : checkRange primeLt4603CheckFn 4320 80 = true := by decide
private theorem p4603_c55 : checkRange primeLt4603CheckFn 4400 80 = true := by decide
private theorem p4603_c56 : checkRange primeLt4603CheckFn 4480 80 = true := by decide
private theorem p4603_c57 : checkRange primeLt4603CheckFn 4560 43 = true := by decide

private theorem p4603_blk0 {q : ℕ} (hlo : 0 ≤ q) (hhi : q < 640) : primeLt4603CheckFn q = true := by
  rcases lt_or_ge q 320 with hhi | hlo
  · rcases lt_or_ge q 160 with hhi | hlo
    · rcases lt_or_ge q 80 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 0 80 p4603_c0 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 80 80 p4603_c1 q hlo (by omega)
    · rcases lt_or_ge q 240 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 160 80 p4603_c2 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 240 80 p4603_c3 q hlo (by omega)
  · rcases lt_or_ge q 480 with hhi | hlo
    · rcases lt_or_ge q 400 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 320 80 p4603_c4 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 400 80 p4603_c5 q hlo (by omega)
    · rcases lt_or_ge q 560 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 480 80 p4603_c6 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 560 80 p4603_c7 q hlo (by omega)

private theorem p4603_blk1 {q : ℕ} (hlo : 640 ≤ q) (hhi : q < 1280) : primeLt4603CheckFn q = true := by
  rcases lt_or_ge q 960 with hhi | hlo
  · rcases lt_or_ge q 800 with hhi | hlo
    · rcases lt_or_ge q 720 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 640 80 p4603_c8 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 720 80 p4603_c9 q hlo (by omega)
    · rcases lt_or_ge q 880 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 800 80 p4603_c10 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 880 80 p4603_c11 q hlo (by omega)
  · rcases lt_or_ge q 1120 with hhi | hlo
    · rcases lt_or_ge q 1040 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 960 80 p4603_c12 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 1040 80 p4603_c13 q hlo (by omega)
    · rcases lt_or_ge q 1200 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 1120 80 p4603_c14 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 1200 80 p4603_c15 q hlo (by omega)

private theorem p4603_blk2 {q : ℕ} (hlo : 1280 ≤ q) (hhi : q < 1920) : primeLt4603CheckFn q = true := by
  rcases lt_or_ge q 1600 with hhi | hlo
  · rcases lt_or_ge q 1440 with hhi | hlo
    · rcases lt_or_ge q 1360 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 1280 80 p4603_c16 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 1360 80 p4603_c17 q hlo (by omega)
    · rcases lt_or_ge q 1520 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 1440 80 p4603_c18 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 1520 80 p4603_c19 q hlo (by omega)
  · rcases lt_or_ge q 1760 with hhi | hlo
    · rcases lt_or_ge q 1680 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 1600 80 p4603_c20 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 1680 80 p4603_c21 q hlo (by omega)
    · rcases lt_or_ge q 1840 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 1760 80 p4603_c22 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 1840 80 p4603_c23 q hlo (by omega)

private theorem p4603_blk3 {q : ℕ} (hlo : 1920 ≤ q) (hhi : q < 2560) : primeLt4603CheckFn q = true := by
  rcases lt_or_ge q 2240 with hhi | hlo
  · rcases lt_or_ge q 2080 with hhi | hlo
    · rcases lt_or_ge q 2000 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 1920 80 p4603_c24 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 2000 80 p4603_c25 q hlo (by omega)
    · rcases lt_or_ge q 2160 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 2080 80 p4603_c26 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 2160 80 p4603_c27 q hlo (by omega)
  · rcases lt_or_ge q 2400 with hhi | hlo
    · rcases lt_or_ge q 2320 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 2240 80 p4603_c28 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 2320 80 p4603_c29 q hlo (by omega)
    · rcases lt_or_ge q 2480 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 2400 80 p4603_c30 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 2480 80 p4603_c31 q hlo (by omega)

private theorem p4603_blk4 {q : ℕ} (hlo : 2560 ≤ q) (hhi : q < 3200) : primeLt4603CheckFn q = true := by
  rcases lt_or_ge q 2880 with hhi | hlo
  · rcases lt_or_ge q 2720 with hhi | hlo
    · rcases lt_or_ge q 2640 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 2560 80 p4603_c32 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 2640 80 p4603_c33 q hlo (by omega)
    · rcases lt_or_ge q 2800 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 2720 80 p4603_c34 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 2800 80 p4603_c35 q hlo (by omega)
  · rcases lt_or_ge q 3040 with hhi | hlo
    · rcases lt_or_ge q 2960 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 2880 80 p4603_c36 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 2960 80 p4603_c37 q hlo (by omega)
    · rcases lt_or_ge q 3120 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 3040 80 p4603_c38 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 3120 80 p4603_c39 q hlo (by omega)

private theorem p4603_blk5 {q : ℕ} (hlo : 3200 ≤ q) (hhi : q < 3840) : primeLt4603CheckFn q = true := by
  rcases lt_or_ge q 3520 with hhi | hlo
  · rcases lt_or_ge q 3360 with hhi | hlo
    · rcases lt_or_ge q 3280 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 3200 80 p4603_c40 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 3280 80 p4603_c41 q hlo (by omega)
    · rcases lt_or_ge q 3440 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 3360 80 p4603_c42 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 3440 80 p4603_c43 q hlo (by omega)
  · rcases lt_or_ge q 3680 with hhi | hlo
    · rcases lt_or_ge q 3600 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 3520 80 p4603_c44 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 3600 80 p4603_c45 q hlo (by omega)
    · rcases lt_or_ge q 3760 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 3680 80 p4603_c46 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 3760 80 p4603_c47 q hlo (by omega)

private theorem p4603_blk6 {q : ℕ} (hlo : 3840 ≤ q) (hhi : q < 4480) : primeLt4603CheckFn q = true := by
  rcases lt_or_ge q 4160 with hhi | hlo
  · rcases lt_or_ge q 4000 with hhi | hlo
    · rcases lt_or_ge q 3920 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 3840 80 p4603_c48 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 3920 80 p4603_c49 q hlo (by omega)
    · rcases lt_or_ge q 4080 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 4000 80 p4603_c50 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 4080 80 p4603_c51 q hlo (by omega)
  · rcases lt_or_ge q 4320 with hhi | hlo
    · rcases lt_or_ge q 4240 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 4160 80 p4603_c52 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 4240 80 p4603_c53 q hlo (by omega)
    · rcases lt_or_ge q 4400 with hhi | hlo
      · exact checkRange_sound primeLt4603CheckFn 4320 80 p4603_c54 q hlo (by omega)
      · exact checkRange_sound primeLt4603CheckFn 4400 80 p4603_c55 q hlo (by omega)

private theorem p4603_blk7 {q : ℕ} (hlo : 4480 ≤ q) (hhi : q < 4603) : primeLt4603CheckFn q = true := by
  rcases lt_or_ge q 4560 with hhi | hlo
  · exact checkRange_sound primeLt4603CheckFn 4480 80 p4603_c56 q hlo (by omega)
  · exact checkRange_sound primeLt4603CheckFn 4560 43 p4603_c57 q hlo (by omega)

private theorem primeLt4603CheckFn_all {q : ℕ} (hhi : q < 4603) : primeLt4603CheckFn q = true := by
  have hlo : 0 ≤ q := Nat.zero_le q
  rcases lt_or_ge q 2560 with hhi | hlo
  · rcases lt_or_ge q 1280 with hhi | hlo
    · rcases lt_or_ge q 640 with hhi | hlo
      · exact p4603_blk0 hlo hhi
      · exact p4603_blk1 hlo hhi
    · rcases lt_or_ge q 1920 with hhi | hlo
      · exact p4603_blk2 hlo hhi
      · exact p4603_blk3 hlo hhi
  · rcases lt_or_ge q 3840 with hhi | hlo
    · rcases lt_or_ge q 3200 with hhi | hlo
      · exact p4603_blk4 hlo hhi
      · exact p4603_blk5 hlo hhi
    · rcases lt_or_ge q 4480 with hhi | hlo
      · exact p4603_blk6 hlo hhi
      · exact p4603_blk7 hlo hhi

private theorem prime_lt_4603_dvd_primorials {q : ℕ} (hq : q.Prime) (hlt : q < 4603) :
    ∃ P ∈ primorials4603, q ∣ P := by
  have hok := primeLt4603CheckFn_all hlt
  have h2 : 2 ≤ q := hq.two_le
  have hpass : (memNat q primesLt71 || allNotDvd q primesLt71) = true := by
    rw [Bool.or_eq_true]
    by_cases hlt71 : q < 71
    · left
      have hmem := prime_lt_71_mem hq hlt71
      simp only [primesLt71, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · right
      apply allNotDvd_of_prime hq
      intro d hd
      have hdp := primesLt71_prime d hd
      have hdlt : d < 71 := by
        simp only [primesLt71, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact ⟨hdp.one_lt, by omega⟩
  unfold primeLt4603CheckFn at hok
  rw [if_pos h2, if_pos hpass] at hok
  rw [primorials4603_eq_map]
  exact anyMemBlocks_dvd_map_prod hok

private def fastIsPrime21M (p : ℕ) : Bool :=
  if p < 4603 then
    2 ≤ p && (memNat p primesLt71 || allNotDvd p primesLt71)
  else if p < 21187609 then
    allCoprime p primorials4603
  else
    false

private theorem fastIsPrime21M_sound {p : ℕ} (hp : fastIsPrime21M p = true) : p.Prime := by
  unfold fastIsPrime21M at hp
  split_ifs at hp with hlt1 hlt2
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hp
    rcases hp with ⟨hp2, hmem | hall⟩
    · exact primesLt71_prime p (memNat_sound hmem)
    · by_contra hnp
      have hsq := minFac_mul_self_le hp2 hnp
      have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
      have hq_lt71 : p.minFac < 71 := by nlinarith
      have hq_mem : p.minFac ∈ primesLt71 := prime_lt_71_mem hq_prime hq_lt71
      exact allNotDvd_sound hall p.minFac hq_mem hq_dvd
  · have hp2 : 2 ≤ p := by omega
    by_contra hnp
    have hsq := minFac_mul_self_le hp2 hnp
    have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hq_lt : p.minFac < 4603 := by nlinarith
    obtain ⟨P, hPmem, hPdvd⟩ := prime_lt_4603_dvd_primorials hq_prime hq_lt
    have hgcd : Nat.gcd p P = 1 := allCoprime_sound hp P hPmem
    exact hq_prime.not_dvd_one (hgcd ▸ Nat.dvd_gcd hq_dvd hPdvd)

-- =============================================================================
-- SECTION 2: FUEL-BASED MODULAR EXPONENTIATION AND BASE-2 POCKLINGTON CERTIFIER
-- =============================================================================

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
      if e = 0 then 1
      else
        let half := powModFuel fuel ((a * a) % m) (e / 2) m
        if e % 2 = 1 then (a * half) % m else half

private theorem powModFuel_eq (m : ℕ) (hm : 1 < m) :
    ∀ (fuel a e : ℕ), e < 2 ^ fuel → powModFuel fuel a e m = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
      intro a e he
      have he0 : e = 0 := by simp at he; omega
      subst he0
      simp [powModFuel, Nat.mod_eq_of_lt hm]
  | succ f ih =>
      intro a e he
      simp only [powModFuel]
      split_ifs with he0 hodd
      · subst he0
        simp [Nat.mod_eq_of_lt hm]
      · have hhalf_lt : e / 2 < 2 ^ f := by
          rw [pow_succ] at he
          omega
        rw [ih ((a * a) % m) (e / 2) hhalf_lt]
        have hsq : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
          rw [← Nat.pow_mod, ← sq, ← pow_mul]
        rw [hsq]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [he_eq, pow_succ, mul_comm]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · have hhalf_lt : e / 2 < 2 ^ f := by
          rw [pow_succ] at he
          omega
        rw [ih ((a * a) % m) (e / 2) hhalf_lt]
        have hsq : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
          rw [← Nat.pow_mod, ← sq, ← pow_mul]
        rw [hsq]
        have he_eq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [he_eq]

private theorem pocklington_prime {p k q a : ℕ}
    (hp2 : 2 ≤ p)
    (hk_pos : 0 < k)
    (hq : q.Prime)
    (hp_lt_q2 : p < q * q)
    (hpow_full : a ^ (k * q) % p = 1)
    (hgcd : Nat.gcd (a ^ k % p - 1) p = 1) :
    p.Prime := by
  by_contra hnp
  set r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrdvd : r ∣ p := Nat.minFac_dvd p
  have hr2 : r * r ≤ p := minFac_mul_self_le hp2 hnp
  haveI : Fact r.Prime := ⟨hr⟩
  let u : ZMod r := (a : ZMod r)
  have hmod_p : a ^ (k * q) ≡ 1 [MOD p] := by
    rw [Nat.ModEq, hpow_full, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hmod_r : a ^ (k * q) ≡ 1 [MOD r] := hmod_p.of_dvd hrdvd
  have hu_full : u ^ (k * q) = 1 := by
    have hz : ((a ^ (k * q) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ r).mpr hmod_r
    simpa [u] using hz
  have hu_ne0 : u ≠ 0 := by
    intro h0
    have hkq_pos : 0 < k * q := Nat.mul_pos hk_pos hq.pos
    rw [h0, zero_pow (Nat.ne_of_gt hkq_pos)] at hu_full
    exact zero_ne_one hu_full
  have hu_k_ne1 : u ^ k ≠ 1 := by
    intro hk1
    set w := a ^ k % p
    have hw_pos : 1 ≤ w := by
      by_contra h0
      have hw0 : w = 0 := by omega
      have hgcd0 : Nat.gcd (w - 1) p = p := by
        rw [hw0]
        simp
      omega
    have hw_mod_p : w ≡ a ^ k [MOD p] := Nat.mod_modEq (a ^ k) p
    have hw_mod_r : w ≡ a ^ k [MOD r] := hw_mod_p.of_dvd hrdvd
    have hw_zmod : (w : ZMod r) = 1 := by
      have hz : ((w : ℕ) : ZMod r) = ((a ^ k : ℕ) : ZMod r) :=
        (ZMod.natCast_eq_natCast_iff _ _ r).mpr hw_mod_r
      have hpow_z : ((a ^ k : ℕ) : ZMod r) = u ^ k := by simp [u]
      rw [hz, hpow_z, hk1]
    have hw1_zmod : ((w - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub hw_pos, Nat.cast_one, hw_zmod, sub_self]
    have hrdvd_w1 : r ∣ w - 1 := (ZMod.natCast_eq_zero_iff (w - 1) r).mp hw1_zmod
    have hrdvd_gcd : r ∣ Nat.gcd (w - 1) p := Nat.dvd_gcd hrdvd_w1 hrdvd
    rw [hgcd] at hrdvd_gcd
    exact hr.not_dvd_one hrdvd_gcd
  have hdvd_full : orderOf u ∣ k * q := orderOf_dvd_of_pow_eq_one hu_full
  have hndvd_k : ¬ (orderOf u ∣ k) := by
    intro h
    exact hu_k_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hq_dvd_ord : q ∣ orderOf u := by
    by_contra hnq
    have hcop : Nat.Coprime (orderOf u) q := (hq.coprime_iff_not_dvd.mpr hnq).symm
    exact hndvd_k (hcop.dvd_of_dvd_mul_right hdvd_full)
  have hord_dvd_r1 : orderOf u ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu_ne0)
  have hq_dvd_r1 : q ∣ r - 1 := dvd_trans hq_dvd_ord hord_dvd_r1
  have hr_two : 2 ≤ r := hr.two_le
  have hq_le_r1 : q ≤ r - 1 := Nat.le_of_dvd (by omega) hq_dvd_r1
  have hq_lt_r : q < r := by omega
  nlinarith

private def checkPocklington2 (p kh : ℕ) : Bool :=
  let k := 2 * kh
  let q := (p - 1) / k
  if 2 ≤ p ∧ 0 < k ∧ k < 131072 ∧ k * q + 1 = p ∧ p < q * q ∧ q < 21187609 then
    if fastIsPrime21M q then
      let u := powModFuel 17 2 k p
      (Nat.gcd (u - 1) p == 1) && (powModFuel 25 u q p == 1)
    else
      false
  else
    false

private theorem checkPocklington2_sound {p kh : ℕ} (h : checkPocklington2 p kh = true) : p.Prime := by
  unfold checkPocklington2 at h
  dsimp only at h
  split_ifs at h with hcond hq_bool
  rcases hcond with ⟨hp2, hk_pos, hk_lt, hkq_eq, hp_lt_q2, hq_lt⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hgcd_u, hpow_u⟩
  have hq_prime : ((p - 1) / (2 * kh)).Prime := fastIsPrime21M_sound hq_bool
  have hp1 : 1 < p := by omega
  have hk_lt_pow : 2 * kh < 2 ^ 17 := by
    have h17 : (2 : ℕ) ^ 17 = 131072 := by decide
    omega
  have hq_lt_pow : (p - 1) / (2 * kh) < 2 ^ 25 := by
    have h25 : (2 : ℕ) ^ 25 = 33554432 := by decide
    omega
  have hu_eq : powModFuel 17 2 (2 * kh) p = 2 ^ (2 * kh) % p :=
    powModFuel_eq p hp1 17 2 (2 * kh) hk_lt_pow
  rw [hu_eq] at hgcd_u hpow_u
  have hpow_full : 2 ^ (2 * kh * ((p - 1) / (2 * kh))) % p = 1 := by
    have heval := powModFuel_eq p hp1 25 (2 ^ (2 * kh) % p) ((p - 1) / (2 * kh)) hq_lt_pow
    rw [heval] at hpow_u
    rw [← Nat.pow_mod, ← pow_mul] at hpow_u
    exact hpow_u
  exact pocklington_prime hp2 hk_pos hq_prime hp_lt_q2 hpow_full hgcd_u

-- =============================================================================
-- SECTION 3: SINGLE-PASS DEFICIT-ENCODED PRIME-LADDER ENGINE
-- =============================================================================

private def largestOddLe (n : ℕ) : ℕ :=
  if n % 2 == 1 then n else n - 1

private theorem largestOddLe_le (n : ℕ) : largestOddLe n ≤ n := by
  unfold largestOddLe
  split_ifs <;> omega

private def decodeDeficitStep (D a b : ℕ) : ℕ :=
  largestOddLe (a + a / D) - 2 * b

private theorem decodeDeficitStep_le (D a b : ℕ) :
    decodeDeficitStep D a b ≤ a + a / D := by
  unfold decodeDeficitStep
  have h := largestOddLe_le (a + a / D)
  omega

private theorem mul_decodeDeficitStep_le {D a b : ℕ} :
    D * decodeDeficitStep D a b ≤ (D + 1) * a := by
  have hle : decodeDeficitStep D a b ≤ a + a / D := decodeDeficitStep_le D a b
  have hdiv : D * (a / D) ≤ a := Nat.mul_div_le a D
  calc
    D * decodeDeficitStep D a b ≤ D * (a + a / D) := Nat.mul_le_mul_left D hle
    _ = D * a + D * (a / D) := Nat.mul_add D a (a / D)
    _ ≤ D * a + a := Nat.add_le_add_left hdiv (D * a)
    _ = (D + 1) * a := by rw [Nat.add_mul, Nat.one_mul]

private def checkDeficitLadderTo (D : ℕ) (isPrime : ℕ → Bool) (hi : ℕ) : ℕ → List ℕ → Bool
  | a, [] => a == hi
  | a, b :: rest =>
      let p := decodeDeficitStep D a b
      decide (a < p) && isPrime p && checkDeficitLadderTo D isPrime hi p rest

private theorem deficitLadderTo_sound
    (D : ℕ) (isPrime : ℕ → Bool) (hisPrime : ∀ {p : ℕ}, isPrime p = true → p.Prime)
    (hi : ℕ) :
    ∀ (bs : List ℕ) (a m : ℕ),
      checkDeficitLadderTo D isPrime hi a bs = true →
      a ≤ m → m < hi →
      ∃ p : ℕ, p.Prime ∧ m < p ∧ D * p ≤ (D + 1) * m := by
  intro bs
  induction bs with
  | nil =>
      intro a m hchk hlo hhi
      simp only [checkDeficitLadderTo, beq_iff_eq] at hchk
      omega
  | cons b rest ih =>
      intro a m hchk hlo hhi
      change (decide (a < decodeDeficitStep D a b) &&
        isPrime (decodeDeficitStep D a b) &&
        checkDeficitLadderTo D isPrime hi (decodeDeficitStep D a b) rest) = true at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlt_ap, hprime_p⟩, hrest⟩
      set p := decodeDeficitStep D a b
      by_cases hmp : m < p
      · refine ⟨p, hisPrime hprime_p, hmp, ?_⟩
        have hmul : D * p ≤ (D + 1) * a := mul_decodeDeficitStep_le
        have hmono : (D + 1) * a ≤ (D + 1) * m := Nat.mul_le_mul_left (D + 1) hlo
        exact le_trans hmul hmono
      · exact ih p m hrest (by omega) hhi

private def unpackBytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len + 1, packed => (packed % 256) :: unpackBytes len (packed / 256)

private def checkS (lo hi len packed : ℕ) : Bool :=
  checkDeficitLadderTo 650 fastIsPrime21M hi lo (unpackBytes len packed)

private theorem checkS_sound {lo hi len packed x : ℕ}
    (hok : checkS lo hi len packed = true) (hlo : lo ≤ x) (hhi : x < hi) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x :=
  deficitLadderTo_sound 650 fastIsPrime21M fastIsPrime21M_sound hi
    (unpackBytes len packed) lo x hok hlo hhi

private def unpackTriples : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | len + 1, packed =>
      let entry := packed % 16777216
      (entry % 256, entry / 256) :: unpackTriples len (packed / 16777216)

private def checkPockLadderTo (D hi : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | a, [] => a == hi
  | a, (b, kh) :: rest =>
      let p := decodeDeficitStep D a b
      decide (a < p) && checkPocklington2 p kh && checkPockLadderTo D hi p rest

private theorem pockLadderTo_sound (D hi : ℕ) :
    ∀ (steps : List (ℕ × ℕ)) (a m : ℕ),
      checkPockLadderTo D hi a steps = true →
      a ≤ m → m < hi →
      ∃ p : ℕ, p.Prime ∧ m < p ∧ D * p ≤ (D + 1) * m := by
  intro steps
  induction steps with
  | nil =>
      intro a m hchk hlo hhi
      simp only [checkPockLadderTo, beq_iff_eq] at hchk
      omega
  | cons st rest ih =>
      rcases st with ⟨b, kh⟩
      intro a m hchk hlo hhi
      change (decide (a < decodeDeficitStep D a b) &&
        checkPocklington2 (decodeDeficitStep D a b) kh &&
        checkPockLadderTo D hi (decodeDeficitStep D a b) rest) = true at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlt_ap, hprime_p⟩, hrest⟩
      set p := decodeDeficitStep D a b
      by_cases hmp : m < p
      · refine ⟨p, checkPocklington2_sound hprime_p, hmp, ?_⟩
        have hmul : D * p ≤ (D + 1) * a := mul_decodeDeficitStep_le
        have hmono : (D + 1) * a ≤ (D + 1) * m := Nat.mul_le_mul_left (D + 1) hlo
        exact le_trans hmul hmono
      · exact ih p m hrest (by omega) hhi

private def checkP (lo hi len packed : ℕ) : Bool :=
  checkPockLadderTo 650 hi lo (unpackTriples len packed)

private theorem checkP_sound {lo hi len packed x : ℕ}
    (hok : checkP lo hi len packed = true) (hlo : lo ≤ x) (hhi : x < hi) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x :=
  pockLadderTo_sound 650 hi (unpackTriples len packed) lo x hok hlo hhi

-- =============================================================================
-- SECTION 4: PACKED CHUNKS FOR LADDER 1 (67 SMALL + 175 POCKLINGTON = 242 CHUNKS)
-- =============================================================================

private def s0 : ℕ := 90940908916439730342508427815881607208467789157929944034498555682552806885183945260142239177295469383846101496541546755
private theorem s0_ok : checkS 131072 140939 50 s0 = true := by decide
private def s1 : ℕ := 101342731315938091924547618893730046377455715914991632290725769921494930423456312206119410695784656052020712274242244108
private theorem s1_ok : checkS 140939 151609 50 s1 = true := by decide
private def s2 : ℕ := 20843970919150173129071286823054887529261047327737437190391768967698169710385370101263687968825875559685783083462755584
private theorem s2_ok : checkS 151609 163309 50 s2 = true := by decide
private def s3 : ℕ := 10167872400608285347307664782483489121794814049055206062192464239922364671139199686327887001046900837720337653270839816
private theorem s3_ok : checkS 163309 175759 50 s3 = true := by decide
private def s4 : ℕ := 20648352721444661927833483667381006359470643027990610923184599988829401492685914712030368185433756014083907625452310531
private theorem s4_ok : checkS 175759 189353 50 s4 = true := by decide
private def s5 : ℕ := 90940754990738784247712011323667896031216245572762755882917037282416744028198021080302940450778979569589279221933867520
private theorem s5_ok : checkS 189353 203921 50 s5 = true := by decide
private def s6 : ℕ := 20213232217856210032050277807665045006484976451545805821378941021650482184814174761864382955416447347956376966961499392
private theorem s6_ok : checkS 203921 219613 50 s6 = true := by decide
private def s7 : ℕ := 39718253895070704656069295009779807338210821297803219730474235387173473141044817271225917890554710861673780759101699
private theorem s7_ok : checkS 219613 236701 50 s7 = true := by decide
private def s8 : ℕ := 512999864309243023449741247046329672046063428986339890593760564319336387361605172281305291119555525500036552241382406
private theorem s8_ok : checkS 236701 255053 50 s8 = true := by decide
private def s9 : ℕ := 20173827217194630979896413774506755338804541064915146463070807331013834812970022590867176135806068308512536508795916289
private theorem s9_ok : checkS 255053 274871 50 s9 = true := by decide
private def s10 : ℕ := 78806461931984295935747451810553641527784409548599030256895140361306773617592912536960357865486395955279820902172428
private theorem s10_ok : checkS 274871 296363 50 s10 = true := by decide
private def s11 : ℕ := 100869603617299029079751809144047199383829713490049038377380433045238053474368412303748734564135604844386871504321839112
private theorem s11_ok : checkS 296363 319519 50 s11 = true := by decide
private def s12 : ℕ := 10088919889877267699025966016412423333291068713348390617848040868378571402717875989321610109464224114296255988858816768
private theorem s12_ok : checkS 319519 344543 50 s12 = true := by decide
private def s13 : ℕ := 30852391921514600875806501991784548516191790938836370984195159028312440386934095602392921152967713419342622017389070339
private theorem s13_ok : checkS 344543 371513 50 s13 = true := by decide
private def s14 : ℕ := 30340471261915358239734071481840198825731550313664424018118268281136301747999877068445615201851447245298320521260237064
private theorem s14_ok : checkS 371513 400759 50 s14 = true := by decide
private def s15 : ℕ := 60679244661410084462135272045790585878733195114055742736184627276274459808695376469485342897883926651475101376640581634
private theorem s15_ok : checkS 400759 432323 50 s15 = true := by decide
private def s16 : ℕ := 70845273103800330092775199582501405144183348423184647385659984421850256457428040629513312033856209461508576563295225090
private theorem s16_ok : checkS 432323 466423 50 s16 = true := by decide
private def s17 : ℕ := 30538093957237451760372659828254767234943552783279400973500148376286434720927655345644852444851639460736681479159940104
private theorem s17_ok : checkS 466423 503159 50 s17 = true := by decide
private def s18 : ℕ := 276121871676857600869130074106589174917423477698594507588395586778425891649079972717458119820443114296046577579461122
private theorem s18_ok : checkS 503159 542783 50 s18 = true := by decide
private def s19 : ℕ := 80971430573562071850098561270078848550647404267713434892191854849901903931082501654415090641660770020058232037738938624
private theorem s19_ok : checkS 542783 585619 50 s19 = true := by decide
private def s20 : ℕ := 110995452669522759360627207305580389846041584847130999793892166729913722624033110529372340541997334927405064971801200649
private theorem s20_ok : checkS 585619 631681 50 s20 = true := by decide
private def s21 : ℕ := 70608397511232037319983041862641556883439546075600531877617072593309275618189684076716471632287542928589185816610538242
private theorem s21_ok : checkS 631681 681539 50 s21 = true := by decide
private def s22 : ℕ := 50434722446698539670445561253744857646573110954417716339971825132490037613228399175302154849709173535968177824016105492
private theorem s22_ok : checkS 681539 735391 50 s22 = true := by decide
private def s23 : ℕ := 30300465067314858152422569714988639775587734980218812350237507567693693798436687025901285773962670565197220213221294341
private theorem s23_ok : checkS 735391 793519 50 s23 = true := by decide
private def s24 : ℕ := 10482478226076048609961802481807737211162770095985149386353967014493593128172166025641237778010058187100886903854334222
private theorem s24_ok : checkS 793519 856241 50 s24 = true := by decide
private def s25 : ℕ := 10205437076219929396139603835839760644287559260841578149726033195266458799608506551578499060489460603159434164230554883
private theorem s25_ok : checkS 856241 924059 50 s25 = true := by decide
private def s26 : ℕ := 591036116966887957536714039755642511478981813292694345243746721947802408269385431932773552559042337865170176493159941
private theorem s26_ok : checkS 924059 997333 50 s26 = true := by decide
private def s27 : ℕ := 70963324001060250943971543062912636603679607657155867101158163892419783853918419520969745849645574504512204627012288515
private theorem s27_ok : checkS 997333 1076401 50 s27 = true := by decide
private def s28 : ℕ := 161430636856049909874301626647714454677871655344293260524673228193494745882739676236722512776969973508064332326665062919
private theorem s28_ok : checkS 1076401 1161893 50 s28 = true := by decide
private def s29 : ℕ := 20213392719513263059225815456682549822343414211064083554055134460902535455932947749212495583513049404515822898692359172
private theorem s29_ok : checkS 1161893 1254031 50 s29 = true := by decide
private def s30 : ℕ := 131525904189591800435358336964107679513621383099668759987096990494997121890844168949264631028981912214612274744660328965
private theorem s30_ok : checkS 1254031 1353641 50 s30 = true := by decide
private def s31 : ℕ := 70766163665701272753410130996156631744006675937149514696305039071712645154045556220019547894424155467085370700972819717
private theorem s31_ok : checkS 1353641 1461329 50 s31 = true := by decide
private def s32 : ℕ := 20175072313466732532083979649155384423251248696873221085409942912988805860402464235893974373679018374402060385111375876
private theorem s32_ok : checkS 1461329 1577357 50 s32 = true := by decide
private def s33 : ℕ := 10126470110163160768953817985413261002064377860192206434469346709067764026820259905320048388743439138138654331115803136
private theorem s33_ok : checkS 1577357 1702801 50 s33 = true := by decide
private def s34 : ℕ := 121239973695761166786409801134481201932972002352301345684066364601504163406129737311010003635135115170383150526620699397
private theorem s34_ok : checkS 1702801 1838299 50 s34 = true := by decide
private def s35 : ℕ := 171635295322341641741951778493235074382583894466882526466767854627131902598546640942298250418455202609455645777610211591
private theorem s35_ok : checkS 1838299 1984471 50 s35 = true := by decide
private def s36 : ℕ := 10244987561948363783973140694774331038678434156846366389382551858565080839025534640670188561819860261859798619498086400
private theorem s36_ok : checkS 1984471 2142499 50 s36 = true := by decide
private def s37 : ℕ := 237493658483892520390008781790989179437479497861291934683188060489784083859155824176252214641595023908409465255233032
private theorem s37_ok : checkS 2142499 2312923 50 s37 = true := by decide
private def s38 : ℕ := 131563455610000868600955592822154294957425339202184925402675094341719988901188650499589940808623419803662520392920859136
private theorem s38_ok : checkS 2312923 2497067 50 s38 = true := by decide
private def s39 : ℕ := 1810781413087672017642625195195913353450214069961392356098672495708922575952050176603116451653361445813564473352
private theorem s39_ok : checkS 2497067 2696051 50 s39 = true := by decide
private def s40 : ℕ := 40466476027190634125841233360065902468745679199339417489724328872780418403543076879209794478849794708937639326864969737
private theorem s40_ok : checkS 2696051 2910641 50 s40 = true := by decide
private def s41 : ℕ := 50633123747316180617382477906436165344063574806606559639468120700647820280371900026416058689265903694386459909128782595
private theorem s41_ok : checkS 2910641 3142547 50 s41 = true := by decide
private def s42 : ℕ := 10205429838076050305041527772944851629931415149706269770291867005326285981076656232347897891581369089413468271583953168
private theorem s42_ok : checkS 3142547 3392941 50 s42 = true := by decide
private def s43 : ℕ := 20174135609055171311369361221122902853589592130884507431660999444949854773568772298194167204856907824384119457410712064
private theorem s43_ok : checkS 3392941 3663271 50 s43 = true := by decide
private def s44 : ℕ := 10323479554018624930184759463294181594255509434174347261706032415918677363956424503315141507247355155844576881253941764
private theorem s44_ok : checkS 3663271 3955319 50 s44 = true := by decide
private def s45 : ℕ := 70726611965749302367140411316827533801189137687010036737719895226993829050982136269340650098537327469337617736642396165
private theorem s45_ok : checkS 3955319 4270703 50 s45 = true := by decide
private def s46 : ℕ := 40387376814682860283537580327030126848216340309601712994860572476193039244332788795256028625365793639593897746663408131
private theorem s46_ok : checkS 4270703 4611307 50 s46 = true := by decide
private def s47 : ℕ := 70608705943091013636480797975606119756808583987630019520997865606506181221658900300928670396353187589449919242723399169
private theorem s47_ok : checkS 4611307 4979071 50 s47 = true := by decide
private def s48 : ℕ := 10363651118878558412164062044507892747402512232574677318381211787259443083099482481136820753246286185197177564387737862
private theorem s48_ok : checkS 4979071 5376167 50 s48 = true := by decide
private def s49 : ℕ := 60760664022620805696066558144935639929750800279719083912612250133196446482646397165470176768599391956290250145494336512
private theorem s49_ok : checkS 5376167 5804807 50 s49 = true := by decide
private def s50 : ℕ := 20411167532305333551636726974481638808010594871862765957263083553163453249843149988084815052784258542044048460081861639
private theorem s50_ok : checkS 5804807 6267923 50 s50 = true := by decide
private def s51 : ℕ := 30263060299289655273841591440329705598658494301108559354649294175864847285661369288116807713955650546300285276574058243
private theorem s51_ok : checkS 6267923 6767963 50 s51 = true := by decide
private def s52 : ℕ := 131366294682800344194406353312517537248786540046646093112620737647819835010688358870770782938404840148983144475838644492
private theorem s52_ok : checkS 6767963 7307941 50 s52 = true := by decide
private def s53 : ℕ := 433885020039146726083372239118805552351974067233311503187360844996029690188135217498278062904854185942933892732294405
private theorem s53_ok : checkS 7307941 7891141 50 s53 = true := by decide
private def s54 : ℕ := 50750094221128888020392071476975368361846980110262976334807709139475904753723217519729991375244426625275874334317283073
private theorem s54_ok : checkS 7891141 8520887 50 s54 = true := by decide
private def s55 : ℕ := 40348122703249499051350360078198404088045677827025497145322033187728898121883355003211694744062137143094515379410436103
private theorem s55_ok : checkS 8520887 9200981 50 s55 = true := by decide
private def s56 : ℕ := 30379724765131770917511974913201476832828850904774861456644763076217691516197825046789535740113120847358270556961178907
private theorem s56_ok : checkS 9200981 9935503 50 s56 = true := by decide
private def s57 : ℕ := 30261669659173093484748308931317895570056270523829061820255175775036185790939843812032522899299064398500718307608697092
private theorem s57_ok : checkS 9935503 10728611 50 s57 = true := by decide
private def s58 : ℕ := 30418506925162853022412008279774613561143169290473875718542810824934425900421626021829592864932302935204022456687072513
private theorem s58_ok : checkS 10728611 11585129 50 s58 = true := by decide
private def s59 : ℕ := 80932338793428586254362535454135926239145212848042699816296747795873887536372447703786741607637430881648540908058182913
private theorem s59_ok : checkS 11585129 12510023 50 s59 = true := by decide
private def s60 : ℕ := 101027823749994727884363220179651221160033825679305416966800080231331877228025904244335461867779074155302550971525241089
private theorem s60_ok : checkS 12510023 13508879 50 s60 = true := by decide
private def s61 : ℕ := 131366292270865388563271622425020255057516082909182900648630513645629661805001851536413761516859717170228601563918698757
private theorem s61_ok : checkS 13508879 14587439 50 s61 = true := by decide
private def s62 : ℕ := 30656299982835746425294942073816303703509643020615560481795741293771409877088281270631154647049435290791993556437501446
private theorem s62_ok : checkS 14587439 15752207 50 s62 = true := by decide
private def s63 : ℕ := 40392293660216159450790782067629044567700613973060185742577301294953036605202224289267019699752046976203848719942157314
private theorem s63_ok : checkS 15752207 17009743 50 s63 = true := by decide
private def s64 : ℕ := 72026868529462947900943596553041438367280167816417127380741497141223315308031845328519087491915252149957114565489199620
private theorem s64_ok : checkS 17009743 18367907 50 s64 = true := by decide
private def s65 : ℕ := 323020114839342752846064669123889668876176786599737259846058702320870094682604398033924155656946028149733244178587713537
private theorem s65_ok : checkS 18367907 19834429 50 s65 = true := by decide
private def s66 : ℕ := 9842728419541937954825010981563701934999240787795300420727238646174643443634944616472873147833058316
private theorem s66_ok : checkS 19834429 21156661 42 s66 = true := by decide
private def p0 : ℕ := 11713816589904896074289617989009839184570524956347018918930393113380109559981346217452079702207253077956868029626105258747033593829690238095212819153177765359589886765499312062759
private theorem p0_ok : checkP 21156661 21985031 25 p0 = true := by decide
private def p1 : ℕ := 103902759728207099408497498154914884713909304222213902230230885274034318980192133156282257873765701431987573611591241860234172318807238342603432228819183450696713381984852007907330
private theorem p1_ok : checkP 21985031 22846003 25 p1 = true := by decide
private def p2 : ℕ := 1902713042768952932292145779673158164623532289479925225628812637953721127103636860341650013628573840290823631834591886516801867028766840726650306105156422230902000207890793628427
private theorem p2_ok : checkP 22846003 23740261 25 p2 = true := by decide
private def p3 : ℕ := 50843710638418250280267354852532928696678281270727206387202809744435570621887067520516732590565574028581563541195232118208515446269155505544717829868217216547351003981019866997763
private theorem p3_ok : checkP 23740261 24669767 25 p3 = true := by decide
private def p4 : ℕ := 73007244577966379443921729520539970828221353639484414106120786950883475418127216769154123416128180393668719079460870906043188256410474795755211135034237142164483258243459898758940
private theorem p4_ok : checkP 24669767 25635803 25 p4 = true := by decide
private def p5 : ℕ := 17665821486316338541325787940893129005148438623169081639272680286101395470748601661120881961978634455444773862055148044182716944909783645716191868362082711748776685584542569862144
private theorem p5_ok : checkP 25635803 26639479 25 p5 = true := by decide
private def p6 : ℕ := 30585376288591143293612294000987767371110554477912071286503848740321586302790346234162947855500092275705817807712566751378794054155484458702025611875638828174731309675062157641220
private theorem p6_ok : checkP 26639479 27682663 25 p6 = true := by decide
private def p7 : ℕ := 166464242747948729843108530776640704595629943147746514706114345760364956537657724979431628014339246494938324613056835943632547731254816087750236198510903871197971878708038609142594
private theorem p7_ok : checkP 27682663 28766519 25 p7 = true := by decide
private def p8 : ℕ := 81046215333143354922707133709336680672940422018672930282639679697420092127323195137499854650806968945030293704664638151411378010323474994761417967361948110678517631832303123563272
private theorem p8_ok : checkP 28766519 29893121 25 p8 = true := by decide
private def p9 : ℕ := 39580036945772104926592041056707537600786896322821369850762382033834537896249359122347773229900002292118976690565157928547779435243107380574599242453906338621829343374818592949005
private theorem p9_ok : checkP 29893121 31063751 25 p9 = true := by decide
private def p10 : ℕ := 1777572709565976386321133347554095955695837729912401383841281253954305883063479501796364283910089451318469771561312037760530402078045546502394964032219815443088778273544898350345
private theorem p10_ok : checkP 31063751 32280137 25 p10 = true := by decide
private def p11 : ℕ := 81114973173534183650213781830555820095530058701246771073665964622272692518219549756629624603889953136175413813068251253379972061144349964727933836527405640549082047995051251861767
private theorem p11_ok : checkP 32280137 33544267 25 p11 = true := by decide
private def p12 : ℕ := 108843926503991624850450314903027923441252092858576824718172241720263066037282563211516831380340530667299309183909606864732407359440479305212188412634988697844690380441557422606101
private theorem p12_ok : checkP 33544267 34857883 25 p12 = true := by decide
private def p13 : ℕ := 16401716792752503298295610147555311768853212561354125747907652286698130263358634934447310613904821399542072724580292536819095863861896244251000474268487312590329984668932210018816
private theorem p13_ok : checkP 34857883 36223223 25 p13 = true := by decide
private def p14 : ℕ := 76043958042455604665132850474456671608252100847286645571722403756911927907774023927223118824805828172311948829582409017652991594680162588890976631440010823758618162747533978245376
private theorem p14_ok : checkP 36223223 37641743 25 p14 = true := by decide
private def p15 : ℕ := 25898955762488756385366171888448717265843901516735244356802049394307737855744605995760783728789442390137851743227180995432829492033602883809619098237988846360251665026436636345095
private theorem p15_ok : checkP 37641743 39115943 25 p15 = true := by decide
private def p16 : ℕ := 4371317629134622403901940565987564271966884315899128474503986788322657425481880593594215875040437602296392451541077787861811719692822918810168884270619922828206942401633643062786
private theorem p16_ok : checkP 39115943 40648039 25 p16 = true := by decide
private def p17 : ℕ := 17222357857098730307778224947292064512258255727082448313739919127733522587285143887557918898855290541058078073893434759658839149804627265726837654465042951676767471881679856993282
private theorem p17_ok : checkP 40648039 42239969 25 p17 = true := by decide
private def p18 : ℕ := 4625078620780676322437827368289895927544634476222068658784654528771374492001965963068747430518055688165457634994606384317090339637400062112300011003383283751686267704841707983109
private theorem p18_ok : checkP 42239969 43894463 25 p18 = true := by decide
private def p19 : ℕ := 13361036210623523103579927541441987428681486387951842162721352003267768805405050670511069136780385334375973712022711136104511386061297328987668641192359324707119230043780066373149
private theorem p19_ok : checkP 43894463 45613559 25 p19 = true := by decide
private def p20 : ℕ := 7727096504896622264493060290673324185137307650621297075577960956480303546396185334725650797595469145202047010257358027483346233540826361632094847342009159177198819370079984026891
private theorem p20_ok : checkP 45613559 47400173 25 p20 = true := by decide
private def p21 : ℕ := 191433813811653462210602052271581345361905720192114728060412054118910613180608544632805510069806723491450171346748994646493021195360929662101441750360875762505912231774056878593
private theorem p21_ok : checkP 47400173 49256959 25 p21 = true := by decide
private def p22 : ℕ := 4122755433009205836090542004336390804032360686529674429030833881474874128783271680382010487587628915506791860260034296403040829560948322593426996606739742585910990964337569497088
private theorem p22_ok : checkP 49256959 51186071 25 p22 = true := by decide
private def p23 : ℕ := 70851256652172196324207487263174993181541023886896658608835394690242830313533103336850507833224077190329071972029199750863924646801796548549100260602590348447167182715923556544552
private theorem p23_ok : checkP 51186071 53190547 25 p23 = true := by decide
private def p24 : ℕ := 4311958227861976881395468246800185577468100444736433549575139474249876866477573883395845673877660570458296206341435969533568425189748826335655615280309489541112069623596277878577
private theorem p24_ok : checkP 53190547 55273529 25 p24 = true := by decide
private def p25 : ℕ := 74654455752630643237943301561036071608141463313828735790455189887810084688061565769688336403312623154611658258738124680136112147791616460113533624072137566468654377176788047195399
private theorem p25_ok : checkP 55273529 57438523 25 p25 = true := by decide
private def p26 : ℕ := 6713783899063949259594008767142094460031324909761575490790138259558028380459013998338694572624226329890779200646031404879587132814044242064559963775638953757778394276428867739154
private theorem p26_ok : checkP 57438523 59688389 25 p26 = true := by decide
private def p27 : ℕ := 22161547570946808490915449210485809990122144242594160673263591502814746425679174831014040041098793355198528185582722073791879926531398674615010945639278316195349510983146541160452
private theorem p27_ok : checkP 59688389 62026301 25 p27 = true := by decide
private def p28 : ℕ := 1140702413069658081037366070769190879761683107820517896717942902388189370966957293049497187719077137065034772515196798706976180440018043362485405266725378253268848024694814683660
private theorem p28_ok : checkP 62026301 64455949 25 p28 = true := by decide
private def p29 : ℕ := 1017517913838593554180926480103951973285437235727922478605035564492233452832469743492741582123515753555255263494247765840379574020641431408020838896626352763744610310228902150657
private theorem p29_ok : checkP 64455949 66980513 25 p29 = true := by decide
private def p30 : ℕ := 2791865583548832257288723626017123845960383974058082719284492457118710375810310235673624695425339801954807408518707743635011844322377577992413014281744401173982347790533647309333
private theorem p30_ok : checkP 66980513 69604217 25 p30 = true := by decide
private def p31 : ℕ := 1519847339925702070377206247744423715285322632504044283644340667656854676544355712222016009078290260696789616390947125338993899995790539696852303368564065340198876019460629814022
private theorem p31_ok : checkP 69604217 72330673 25 p31 = true := by decide
private def p32 : ℕ := 253513706930165251247890910613548150554810777424579523068986050175004884220796877594093899750718059118412299569861315512718896712626756214143825197634715847241419093449002452749
private theorem p32_ok : checkP 72330673 75163769 25 p32 = true := by decide
private def p33 : ℕ := 12917572215744215518153002261873889687333131543987549858050250775043574746375875718781321477894759054502124142643819588379823692459766100685634227683769411939317843996850780130583
private theorem p33_ok : checkP 75163769 78107929 25 p33 = true := by decide
private def p34 : ℕ := 132587644988756029599687174565033925081967860878911006833557650883350500768520126005787415754006408579277379733181396665855237195367328225707574382771253022790533136996179523560712
private theorem p34_ok : checkP 78107929 81167629 25 p34 = true := by decide
private def p35 : ℕ := 114417764469122753750584663286434060635791953865305113571182998963862847785116304077875648346392928669736099763738752701594302163244827575845677716341159356028600997400370258994692
private theorem p35_ok : checkP 81167629 84347147 25 p35 = true := by decide
private def p36 : ℕ := 1710784417299423715267327138258994223960016098051596245312228080904803672614175117402990981448714743600896935441873503539451393744159477813688841773973950221373214215447828166912
private theorem p36_ok : checkP 84347147 87651127 25 p36 = true := by decide
private def p37 : ℕ := 75792917934042029105195643667871191286291106293763398818941058738677170293367383561182488210466782550394627752372326107736961815812921419354094721321915044971214661493036845927956
private theorem p37_ok : checkP 87651127 91084519 25 p37 = true := by decide
private def p38 : ℕ := 16146482196873270556149890734220652967520942988427749826034990528852192856082530141529553715779021232056330013881283525726279849087295966184858401529248350852492011510762758480896
private theorem p38_ok : checkP 91084519 94652431 25 p38 = true := by decide
private def p39 : ℕ := 1715981382580694577787129243461562321091539490403896013807040540277470404550221179189963498822858668425540756925261043515166115355027391530515525547233372483311909009576498832404
private theorem p39_ok : checkP 94652431 98360299 25 p39 = true := by decide
private def p40 : ℕ := 4317647396242471656311230566078450409829738964310973987078994598362836840713973838736721103230030954838185236681533574913139805783431003674076001192166989516403576315704128888324
private theorem p40_ok : checkP 98360299 102213113 25 p40 = true := by decide
private def p41 : ℕ := 177481588169866557572798976193505170592086326287312975260750846897264486383351183317731940441818748757101435725305368040008644353400867739330369098783121451104357283057908778682389
private theorem p41_ok : checkP 102213113 106216883 25 p41 = true := by decide
private def p42 : ℕ := 57627983675337118743989887793188489250866229356077883643064550948331786344393300100254333921214353207575406091112025251891084192291428908894606484458297031746020843925124904261128
private theorem p42_ok : checkP 106216883 110377541 25 p42 = true := by decide
private def p43 : ℕ := 888426811254740983780070689235977935455459320304825976466719578521626507901016779712237458021941333228058485984356038576752489091271173787020014509456429767837824262491535837701
private theorem p43_ok : checkP 110377541 114701693 25 p43 = true := by decide
private def p44 : ℕ := 318739882815160809566753439511345658782961726754207305592002169786631926796079505634007610180056093313480356421726735388184176336883774889222934370814476375556054930974622087946756
private theorem p44_ok : checkP 114701693 119195053 25 p44 = true := by decide
private def p45 : ℕ := 254503243726116456224854098088600571535310534300588755445595728810540549032558686713465735727576954949677315655597419941621944598943184408716802881673584453161509477148222623276
private theorem p45_ok : checkP 119195053 123864617 25 p45 = true := by decide
private def p46 : ℕ := 310575505858734295658861913332102559986749800811227350495557167364481075976729537008430933556318433298177450858567686092682314320273411632390965847408988080290637665708148860750085
private theorem p46_ok : checkP 123864617 128717011 25 p46 = true := by decide
private def p47 : ℕ := 75988803540628514663101840538458857401162930011638361525751390691196624062743403635425028085096675504360961998304748228975339145894267702921814872406336473960904621992128978886670
private theorem p47_ok : checkP 128717011 133759201 25 p47 = true := by decide
private def p48 : ℕ := 269158796793506134683880845533979545157967770566896947960797786308847611306512529856097024287355023163868852654376799518964614644975381731789312470251804024709995022975577010547719
private theorem p48_ok : checkP 133759201 138999199 25 p48 = true := by decide
private def p49 : ℕ := 148230303949263232521121808378464724848586087217714180648155007203486537581933793438940191967902848621813659083794231596333760609004470668402187576677319580579124002722354026264326
private theorem p49_ok : checkP 138999199 144444383 25 p49 = true := by decide
private def p50 : ℕ := 5762551340964192347622697366382352911210554821724641373495413485827595706264453114471822052914618616710947646494488234879653423799778072178140718555777753356532571685926257839905
private theorem p50_ok : checkP 144444383 150102863 25 p50 = true := by decide
private def p51 : ℕ := 5325765674940292632142070784836421679821148375594324671546088704117796740165370470991321262659746694416521758160004256402688835072894754372513148966484606171674033855244896569093
private theorem p51_ok : checkP 150102863 155983129 25 p51 = true := by decide
private def p52 : ℕ := 105869531043011123625795139823469162389148292675449996478540292601851030472714639071723295383305945082805449189711098563737720028715386459742543436683616992280823644284945245931025
private theorem p52_ok : checkP 155983129 162093713 25 p52 = true := by decide
private def p53 : ℕ := 47623716183168232849721418085318501171918453034866481510618805137550546556284420903763183961842833589841751459183707187712974369919595736668769085702042140498026070320818241515840
private theorem p53_ok : checkP 162093713 168443489 25 p53 = true := by decide
private def p54 : ℕ := 17413544359452225793591330075664264900429128862225245639246356938867198801276399479388342383455267116777196403210651494079425543569664908242715534559078642034569182316501011530759
private theorem p54_ok : checkP 168443489 175042451 25 p54 = true := by decide
private def p55 : ℕ := 17159784707209416019909267030311379873173888587117147191475401709996897211827591305096849352511927110267448167281146570752059479527440263923304730371614487219366489297452423385364
private theorem p55_ok : checkP 175042451 181900079 25 p55 = true := by decide
private def p56 : ℕ := 3040188604834742218941493267451215717934737716071404924106566216206416377928686977093545436799939157897000760004003475383670675983607190702720665872382153234694938998922241120003
private theorem p56_ok : checkP 181900079 189026017 25 p56 = true := by decide
private def p57 : ℕ := 1714497603818304812710208462424669113181077338977379603979612498246394335010548398800415033654869128814736264329423787160778354924507005938946310195795413651301660316596163721993
private theorem p57_ok : checkP 189026017 196431427 25 p57 = true := by decide
private def p58 : ℕ := 6844644117547079898692799553288554495968349500857854359544384232077564293094789478497215627306544888885189032492335412475757958236950803367449424737791513465735133227735694354438
private theorem p58_ok : checkP 196431427 204126697 25 p58 = true := by decide
private def p59 : ℕ := 445442464621474716805056160254529740295834936447628249379559463906094516649389391375929793073362136491768055980793726363875193047265797485030806329598426037028103013508915319053
private theorem p59_ok : checkP 204126697 212123507 25 p59 = true := by decide
private def p60 : ℕ := 573812558494666371990003937091530779557212821635274157239612568408089777543453271604610084126005353797364287976954242081665703621765672132155499852792080013134570822800618039300
private theorem p60_ok : checkP 212123507 220433923 25 p60 = true := by decide
private def p61 : ℕ := 26472766086812517941907159151615003309152305300787516719225296843776136037392031169458283363716798920353714587515278381461453236249192290360486854344490485723921558711014047060746
private theorem p61_ok : checkP 220433923 229069853 25 p61 = true := by decide
private def p62 : ℕ := 34190959104092147791952498690335549150004619562158292318086358400792455201233509503318987073185911164494655790633548144473406601023474500780493684924938226785555733775183584966661
private theorem p62_ok : checkP 229069853 238043881 25 p62 = true := by decide
private def p63 : ℕ := 381136273343528469210404194727607619300484552531221927818988695786485356216650202401256750302370579998900875136672918679647522281859101113414233887739469443289081620709989735715
private theorem p63_ok : checkP 238043881 247369597 25 p63 = true := by decide
private def p64 : ℕ := 2407516924504515921618381040431800993649535690042167739450647149620980970565261368367363970199293119936488878952175567640194666033193936097496513738256369204226486137346551197449
private theorem p64_ok : checkP 247369597 257060957 25 p64 = true := by decide
private def p65 : ℕ := 40841422340372285859196621494564135000719978687747873887405752801987327507964846933965901104908175206710280775212953050726575539084277100362119984546454616969373191904357668426243
private theorem p65_ok : checkP 257060957 267131911 25 p65 = true := by decide
private def p66 : ℕ := 12853528594231343504190644480942758547170964519566502271668406095927079501215613606096118995796454937552866810386761455923269202791636505747177987073597699527184049242266267006276
private theorem p66_ok : checkP 267131911 277597223 25 p66 = true := by decide
private def p67 : ℕ := 6969770898554189022204813552176146294435051757084001443017517553308236507182023035448376560429043449410108574597277353455647082609645224391752331898702337712162809071423820941570
private theorem p67_ok : checkP 277597223 288473021 25 p67 = true := by decide
private def p68 : ℕ := 307722328497200030999283113220342148981481104132518313412851467681392721642267600637851178255509641737538079570871632878959167853525078099741333447814466100130571511213550060311062
private theorem p68_ok : checkP 288473021 299774521 25 p68 = true := by decide
private def p69 : ℕ := 17287412557272940438720412203240473469746789829254591940851417914549524662740932557312018027556222971668526394894960704168228970954038149771551031279431472323175277119693255863552
private theorem p69_ok : checkP 299774521 311518663 25 p69 = true := by decide
private def p70 : ℕ := 262138328816458602615298192869609003248400530427613471919594645110346700184885722768883581924308718062551499030109281175032912664927832160788761644001398655058461361239826288981259
private theorem p70_ok : checkP 311518663 323723161 25 p70 = true := by decide
private def p71 : ℕ := 1773111810942923628886387473429309572683247158779911514242566579558778905408307356100206357863621563897468678973182463349603494600268430962090942870118760598436424592080958295334
private theorem p71_ok : checkP 323723161 336405833 25 p71 = true := by decide
private def p72 : ℕ := 112773264550961790712589968407442588103764735975987348629341313166255675317823289504860730042635499996520152712880718571149907802110286933069481079301248570153256322631136127762999
private theorem p72_ok : checkP 336405833 349585367 25 p72 = true := by decide
private def p73 : ℕ := 42615032566826176399168792733476660994229110464532740452340284542621300233735298657014092576027822974475228461918379681021505968248483346327722469299648541515546317865431079102211
private theorem p73_ok : checkP 349585367 363281363 25 p73 = true := by decide
private def p74 : ℕ := 119862001726757373334131582384179058343412713660346902698627262561139859269514368671451505960731877454949320011370092768461108461500337977372673424343269694320703597213923168779523
private theorem p74_ok : checkP 363281363 377513419 25 p74 = true := by decide
private def p75 : ℕ := 307221953484837669161083962518829382262903449074970779589663936002815063920962915161057177682891917833637723356694937918596299675126697848594570767721892843372462238009330807965703
private theorem p75_ok : checkP 377513419 392303609 25 p75 = true := by decide
private def p76 : ℕ := 7218832473510935418847789350819387982713264049618862283293058312709547041858944961358208959038353171763823832441453808717691160769749195483612546630150814019681302713627991696898
private theorem p76_ok : checkP 392303609 407673349 25 p76 = true := by decide
private def p77 : ℕ := 142843695022405868608711844563941715414572713109947812461591166357529336766497224798828808536556647515042642731670781159956569365326125704247368719654038534804035461629227529434626
private theorem p77_ok : checkP 407673349 423645217 25 p77 = true := by decide
private def p78 : ℕ := 1714742451040945907164780276313524996766171255158124813133253108874871737807478957823584800458802742917731670677976694878698710262580095252345537177192419520705351632533481126932
private theorem p78_ok : checkP 423645217 440242723 25 p78 = true := by decide
private def p79 : ℕ := 89658013616086367724773763604534023059977315604625601963531669461384994314194735994458945633668424667985221163821168667599777369096436476274985540329474520187157884280087289142552
private theorem p79_ok : checkP 440242723 457489777 25 p79 = true := by decide
private def p80 : ℕ := 762294556185960656473577059451960842833782974166908889669627757851498041188257157668686355229624535502741911504318029651554426635077699673241565144468397587404347457527166917404
private theorem p80_ok : checkP 457489777 475413097 25 p80 = true := by decide
private def p81 : ℕ := 606387377427592656601846186490696437853149580882679844537564704520349737422042480929593467527285189158343899176343940582671081212004683286334426825702059093681054581607596420127499
private theorem p81_ok : checkP 475413097 494039123 25 p81 = true := by decide
private def p82 : ℕ := 114800632006067609831571577456261880285789994291716466932316799690959258241612150889040703327352607518159184005508688411509800070124262759621791320820713732159819489395600957399047
private theorem p82_ok : checkP 494039123 513394463 25 p82 = true := by decide
private def p83 : ℕ := 397947196190726693691100042061261178041128586907629247806062002995694991403406275244457807553807867339816777007868297177883513279364535109488649735286462692517742201920920565640448
private theorem p83_ok : checkP 513394463 533508511 25 p83 = true := by decide
private def p84 : ℕ := 12224553461241152169902389359378589519992527772247337606102255949280510470290300542843258284141939192962078117794502750181329713209146481133062183659746539721730535593279039578118
private theorem p84_ok : checkP 533508511 554410643 25 p84 = true := by decide
private def p85 : ℕ := 103776875173520079444992832438705099688836257201903927460199160703367852030085852319794554193435904477065332459486904332587686526262483960413926504838877341214270803330067215684618
private theorem p85_ok : checkP 554410643 576131447 25 p85 = true := by decide
private def p86 : ℕ := 1332122599191188658215786863170521381763070614063968388280645760128063323799847017850016752160360816655303993759141629007317817296061734690021149993277376334802033057776628101141
private theorem p86_ok : checkP 576131447 598703407 25 p86 = true := by decide
private def p87 : ℕ := 29506519715084293745448382418471101925091916752864018988456551558902180319879765899234685315984203270653736112794965302002302508604082893796486008863162934133522604601464529639950
private theorem p87_ok : checkP 598703407 622159397 25 p87 = true := by decide
private def p88 : ℕ := 12098185299585384613716715871726070379119942900299043959992383598976250515739194292118644915510571683873712819293826179313476052700042024601587293682247781126970876468679131852312
private theorem p88_ok : checkP 622159397 646534619 25 p88 = true := by decide
private def p89 : ℕ := 12411042131189332205675670712126088043734105630951699230293677903675378697134181548893142800489396759679210013295989956929940699012798913590641950388133437469475580497504359158016
private theorem p89_ok : checkP 646534619 671864873 25 p89 = true := by decide
private def p90 : ℕ := 10257286576065266154778754784772663019229224862144382482266923915215750790475744902080610110026181555650625726225465161342484233723571789507483064406173024027342185956070828023576
private theorem p90_ok : checkP 671864873 698187277 25 p90 = true := by decide
private def p91 : ℕ := 39066579511977990864732893289256760680109285098184615882797645025637793251946109326788960829600304509773771163629093302177399187004625727513106621937882234191863340716920989049861
private theorem p91_ok : checkP 698187277 725541407 25 p91 = true := by decide
private def p92 : ℕ := 725801451788504291607826317492364610983343166749094205904857041041877999959252330419692623234843605346855842170705450311722274273048672160943101796315198475519775469091625062097935
private theorem p92_ok : checkP 725541407 753967363 25 p92 = true := by decide
private def p93 : ℕ := 63888906194385510528697606660015040167623046223449614024638912878643866917750761078402047914237877566248869980551043810005045824303373697629967664331673944487539976160788887043840
private theorem p93_ok : checkP 753967363 783506663 25 p93 = true := by decide
private def p94 : ℕ := 8171798061677108154417724219301417350699043089398081532231392493900075485713318933751675946889341815043169343637812031901049426874829122002864849316812730297046707504463693301780
private theorem p94_ok : checkP 783506663 814203367 25 p94 = true := by decide
private def p95 : ℕ := 1967535535413875373216713856120251506225499180257333543212492326628863549456129307704357590729740523325459916672700702472420804739476281722273426267629838987182108720409834772007
private theorem p95_ok : checkP 814203367 846102779 25 p95 = true := by decide
private def p96 : ℕ := 4582294959919226443260073740776964571980944846872479951681669070769340523419635895299586747441271410310538760158823007411964798127334789886130105039550645222252758144540934713357
private theorem p96_ok : checkP 846102779 879252337 25 p96 = true := by decide
private def p97 : ℕ := 132591374678680300250816735541316526416558296458567730611319458924840961715646775639355408240372536883882032008139633343009658919308309014152264302418456104923939130831559482089752
private theorem p97_ok : checkP 879252337 913700149 25 p97 = true := by decide
private def p98 : ℕ := 146267271208144963053796961780522504650631332836722333686490178848883257126369253709610242922291919194455793965076470263231162909269872038879953136947180212975011348465230412836105
private theorem p98_ok : checkP 913700149 949497781 25 p98 = true := by decide
private def p99 : ℕ := 6458797245012125202169013620356780236811044279079150932226670678020430655127114326251486604603830919342799438236583504863724218102662959477186795173394940753955643835810882623747
private theorem p99_ok : checkP 949497781 986698429 25 p99 = true := by decide
private def p100 : ℕ := 45842937390744172396316535893082507310821183127986354603898827004143593185152885063751118347425724416713987649032365820964076604819129739859789793288811950280660416651038736752949
private theorem p100_ok : checkP 986698429 1025356313 25 p100 = true := by decide
private def p101 : ℕ := 504515682902969045608981017288294692515873648429051859005147298451617545550740258074798089367486108533758920950064084071529829252813738840478114336684348444914694634629078459008525
private theorem p101_ok : checkP 1025356313 1065528769 25 p101 = true := by decide
private def p102 : ℕ := 4119041231486352351066328811003396970389779517069448552393905856037264619660893399810304542199452296791378871759888524415702953483246493523855768776490356799234561014483170498055
private theorem p102_ok : checkP 1065528769 1107274871 25 p102 = true := by decide
private def p103 : ℕ := 86051688054898174770311694116792118713964961774961850757783526926011859045393017514673437849098975287929137849767749924940593632804547187498487782192730006133406855941827562855946
private theorem p103_ok : checkP 1107274871 1150657147 25 p103 = true := by decide
private def p104 : ℕ := 329185634628498561502609270692850010935454062533407298858906355668080987689180424213353581941795679834259627080157633149396532634530884054744281182184116199528036840256076430780453
private theorem p104_ok : checkP 1150657147 1195738807 25 p104 = true := by decide
private def p105 : ℕ := 136332762234564600425871427796991920635693867492528183885006639977311352178420924777126362600317077704628538238574598370934034771730226829089010427475235378678439245742996723971331
private theorem p105_ok : checkP 1195738807 1242586727 25 p105 = true := by decide
private def p106 : ℕ := 440830350065268304190150034793442606602012073160742392360244518104605738020322788524061449298857437635240978414205464884407874539280966593267075202909636286661228746115025390320650
private theorem p106_ok : checkP 1242586727 1291269989 25 p106 = true := by decide
private def p107 : ℕ := 1132797488244300716137580121975721809512430538777011486198965605384954740791393026619227645247576232633737428235785813403369551669291831153670577966584552058295889739586880762033437
private theorem p107_ok : checkP 1291269989 1341860783 25 p107 = true := by decide
private def p108 : ℕ := 418332686592390895737990969137867594257339063593914220122874710690840878299549193034024041802547093802034534972123142517825392582679609389329426154574884809877273511522167141967656
private theorem p108_ok : checkP 1341860783 1394433779 25 p108 = true := by decide
private def p109 : ℕ := 81494885860108269607561134040126769582028732113127600720994186128092391361573520315483427928338554034831697396074010407949593676004082423702041512259319718119517619036085035366667
private theorem p109_ok : checkP 1394433779 1449066763 25 p109 = true := by decide
private def p110 : ℕ := 643361034421204734876853558486420882007139016113715602498951976033615118301615938925360764899720557839409351479794659557069524575574153171370798360821100667232149506476883799353156
private theorem p110_ok : checkP 1449066763 1505839879 25 p110 = true := by decide
private def p111 : ℕ := 153102963554735491331141700642013124556643931423013127163937326997542753707883019221804610234376000392574769435535453145779316276113735222306297303818054978278907530032987832994343
private theorem p111_ok : checkP 1505839879 1564837717 25 p111 = true := by decide
private def p112 : ℕ := 8231898141390748916951044738306532963972277851752570264450914351820489509920391187741241023345428263593649501621440560720836656056066156985875407523863576302545246624521390477132
private theorem p112_ok : checkP 1564837717 1626146861 25 p112 = true := by decide
private def p113 : ℕ := 6656407842801004757847992482604611993907501853536983834443002731592363787279575536727993188585996777395224330747410782430062145012337656854785352600429672476179138297893891385858
private theorem p113_ok : checkP 1626146861 1689858031 25 p113 = true := by decide
private def p114 : ℕ := 162729814474178535860694124496535449855824643453523775038734485500902408901603424980847430845246331961183855479015297270571617455585653790806911700138799153305987455624264235983387
private theorem p114_ok : checkP 1689858031 1756065581 25 p114 = true := by decide
private def p115 : ℕ := 70851761634762979782442678032435188069292758100589584622002537894907374302535479607763452786849128744096951258745344702206617422630418854251918960962854716731156805601971761329438
private theorem p115_ok : checkP 1756065581 1824867439 25 p115 = true := by decide
private def p116 : ℕ := 4502453720453280106933272057153503912951100550154783036821041945570032481110571257736259193592844805565387195342307853779241742972151573788923385063540955228739051224244844373310
private theorem p116_ok : checkP 1824867439 1896364703 25 p116 = true := by decide
private def p117 : ℕ := 170706456520306150266835756796498019464207273090719168046095521656720224284099098512914092442856696741988401610861806021707113098423587031627271345152850467519167616222454573417842
private theorem p117_ok : checkP 1896364703 1970662769 25 p117 = true := by decide
private def p118 : ℕ := 924872250197461853260606191589538209110152648632138748688384044819858450895389037403054390868349565391629854117746939270844057100618725499022858633086456369181648870532297496050690
private theorem p118_ok : checkP 1970662769 2047872187 25 p118 = true := by decide
private def p119 : ℕ := 29004274621223070019924924326950542400813145169039269834374211857671298962408973597707678476057786532882713361034318498519182827085306010365386460234124031667653437673460962536744
private theorem p119_ok : checkP 2047872187 2128107077 25 p119 = true := by decide
private def p120 : ℕ := 1389482409413665489808776477821171576613812792473581235264422754403116615295896450965489654566452196646846596121959517695117543675896673664341734939311274913149682292674779645352963
private theorem p120_ok : checkP 2128107077 2211485431 25 p120 = true := by decide
private def p121 : ℕ := 1228554665009654241115062281565997843259329035574281775905281993617848229548116543838404965203872124294767439486205083772340726228180169391442177989393524421709304333588979804187677
private theorem p121_ok : checkP 2211485431 2298130127 25 p121 = true := by decide
private def p122 : ℕ := 95422321660933384923309237312822875312837158600784414357717914707918109321040421958911199255424412749903369915444961946287423290459703970738150620098286305052397358194176777321483
private theorem p122_ok : checkP 2298130127 2388170027 25 p122 = true := by decide
private def p123 : ℕ := 4439336106384792181404042320275772200100434504817737998727482903026139847855578306628543822319528109430853346376871318820558676888564984520884073773722663738165917059058424304148
private theorem p123_ok : checkP 2388170027 2481737021 25 p123 = true := by decide
private def p124 : ℕ := 1493511642631706967547890205671736654524793842547629024564075366077759244436278235154746080461143690295086856335880622205152470655891211971193941823193988263845551313878989232784422
private theorem p124_ok : checkP 2481737021 2578970393 25 p124 = true := by decide
private def p125 : ℕ := 619187280193271120212531271478819409670736793363590058633271833064417141078789583911487708134350680444228341008817960868632808632089265719306728560189857859752468090971402443338002
private theorem p125_ok : checkP 2578970393 2680013183 25 p125 = true := by decide
private def p126 : ℕ := 615887587135876250998323006861867128575102002415142852425070009309992459453722556481186746976035310419528132507187500156807837464145607282252940992047841456015603855408536503112193
private theorem p126_ok : checkP 2680013183 2785015187 25 p126 = true := by decide
private def p127 : ℕ := 1386827892313852750519196079468275803973274863660723136883966360707236866194193383793829073558465735049264626984387249688254845284076973052156666218903235242664141437084242279806235
private theorem p127_ok : checkP 2785015187 2894131003 25 p127 = true := by decide
private def p128 : ℕ := 35144168162131969350246628831806172888347451705999084322235035381192778915723857994464370650560848450720864102640055264128026603282001242375167671281655425150867108005632058356480
private theorem p128_ok : checkP 2894131003 3007521691 25 p128 = true := by decide
private def p129 : ℕ := 16022067645721116111582893390109409079420367392769287444216080067863749514724635729848905300359775897862899759623059741547047999223712731467810729715259949959343935335826241568010
private theorem p129_ok : checkP 3007521691 3125355047 25 p129 = true := by decide
private def p130 : ℕ := 574726404185812858436398755412032607460666482668144246195140710597400448188645572970211548318648498500594202334592403066220597324421385378384216998036298352624794880791396856427526
private theorem p130_ok : checkP 3125355047 3247805063 25 p130 = true := by decide
private def p131 : ℕ := 1625592673658691766252191454555398244644366415900808800175464231903633697018067195429485153954708389806353577036877445017499255424334362426065018455534365860308977856953429391238409
private theorem p131_ok : checkP 3247805063 3375052693 25 p131 = true := by decide
private def p132 : ℕ := 167939614786186194123145018810398616139085804718907254929859369127856071818250158643897669014337722813370463219765911500175852943964251358385036395900901597129945028158814849042695
private theorem p132_ok : checkP 3375052693 3507285913 25 p132 = true := by decide
private def p133 : ℕ := 37810216951370745296264786308377153450779848664113136120580811673336968022240956440335564960571767530477007819978708687180261301170995285172434123874371638295962568350177403422732
private theorem p133_ok : checkP 3507285913 3644700523 25 p133 = true := by decide
private def p134 : ℕ := 10515528217190933044064416829347072132813863422207625077850403810382983938336661179504662572445927334915028997850133176706154276424306658714196544040901591549643752242033950899208
private theorem p134_ok : checkP 3644700523 3787498829 25 p134 = true := by decide
private def p135 : ℕ := 308865221034734397244882600082899588336758147530350626297563603117424133669188348202142855786329992235662440133961549225220654782904072279290040398914726299631336688929174632623616
private theorem p135_ok : checkP 3787498829 3935892349 25 p135 = true := by decide
private def p136 : ℕ := 422894919515278947718314924559863439890801914067387303014237954090774838895388951248352808467862071623851199501119187587650772336297133515712766283134045777196273890064945538871335
private theorem p136_ok : checkP 3935892349 4090099379 25 p136 = true := by decide
private def p137 : ℕ := 1604317306530746133774634530997146832886947471477064299622546292458441135911397218358013705573585307829693108919169099175916452700936289591605765082712147544364854050996208675125761
private theorem p137_ok : checkP 4090099379 4250348149 25 p137 = true := by decide
private def p138 : ℕ := 13362525544702598420712359686030263362020214376477639906066895404226134463615800598115093997976053485502829749954745252612347333304320046366982165536286804709174562977715471708196
private theorem p138_ok : checkP 4250348149 4416876083 25 p138 = true := by decide
private def p139 : ℕ := 89854652878669548371926629219709644420254843391353575528962575817397922359249805227646625006409856167603655553965341450782579075414458907027769598559154264394559627416462128421403
private theorem p139_ok : checkP 4416876083 4589928619 25 p139 = true := by decide
private def p140 : ℕ := 187797729599252868601319598931016258803205367266506482262036150330017996115006132324868746349579576398940057811475421459396435294336503172142086719721848520563959655788285423508244
private theorem p140_ok : checkP 4589928619 4769761037 25 p140 = true := by decide
private def p141 : ℕ := 817423774310530796245473435217695326648674421043447849950883988595448241097157936625787874884273606938937880470803712829766693104593672261891400755017463940257125102405621467205391
private theorem p141_ok : checkP 4769761037 4956639581 25 p141 = true := by decide
private def p142 : ℕ := 106322892012714935495121758831039520904049511554881917330195559481821600069086085330885301247055095024911707090234604513246263811722234275813240674507416016775182854845784880388165
private theorem p142_ok : checkP 4956639581 5150839559 25 p142 = true := by decide
private def p143 : ℕ := 172286674377506860346595538020580138900848534658821301367391616101271161383595763133027894381845672279782569611738045047640773883727499247271051247707211161227808032648628424226090
private theorem p143_ok : checkP 5150839559 5352647803 25 p143 = true := by decide
private def p144 : ℕ := 10075320506155715005137458918197535154556511443835781198757485172067892070863792089876247230002073401674463879940123024888752809633537880263826267718431813456269489854176431227910
private theorem p144_ok : checkP 5352647803 5562363463 25 p144 = true := by decide
private def p145 : ℕ := 28369066442010215732205386940573124190280494803011210547981709136683472455935594661305625281454495797246026640900473202584406311731616029481838725012877450615086740302258029954311
private theorem p145_ok : checkP 5562363463 5780295809 25 p145 = true := by decide
private def p146 : ℕ := 46673724383238928491882363509521855141199998569835984497276904843814359002937257061570359089720558114200972112588751678005759900583995593830132035620692646199872036231087330894857
private theorem p146_ok : checkP 5780295809 6006766679 25 p146 = true := by decide
private def p147 : ℕ := 30458058888479822149454148292445482848579471088474369777050341787016185888603811735186146871328155494012563946280765629913627927524518182671678402083920288590026237783194841707789
private theorem p147_ok : checkP 6006766679 6242111123 25 p147 = true := by decide
private def p148 : ℕ := 1721451500844582319375587153169077818087843828499050178371261874576266130820276020877904382466549438845467824573216373478306448627645543344478619534634013624537715612844330014058273
private theorem p148_ok : checkP 6242111123 6486676169 25 p148 = true := by decide
private def p149 : ℕ := 25203970965282492170618126313858903625056631412477155178290056299473497495874604702006044334627450321077763677576548246518564613598774488689677175778725611520139764329850775583503
private theorem p149_ok : checkP 6486676169 6740823317 25 p149 = true := by decide
private def p150 : ℕ := 428340153268590917341610185998588785047160728701066084106155188505408505798044256946397169741445657795278599135370517424235309869927601597911780308939704237174701844350407356306980
private theorem p150_ok : checkP 6740823317 7004927491 25 p150 = true := by decide
private def p151 : ℕ := 1412728887973379511996498529587350557648238197291266137842308905936319733803000492918971536784619332569094584166857494921374281169624867186406998002169471978538297879451805146895884
private theorem p151_ok : checkP 7004927491 7279379249 25 p151 = true := by decide
private def p152 : ℕ := 60344746625524634788808007850402621585197523814270490272317299183653714779042865541104735004588253223794159647868482506566680847079066465141441110619789775257362286864738166195752
private theorem p152_ok : checkP 7279379249 7564584263 25 p152 = true := by decide
private def p153 : ℕ := 893153617206964386404517898400884814446384007408871852099941516583536341066430960231764160843773544028807944155773002821792903189339165418722262314955506282791888344177062730118914
private theorem p153_ok : checkP 7564584263 7860963469 25 p153 = true := by decide
private def p154 : ℕ := 20579375042303150347726400439448264238132773782501212988451463310271742571140087628171901179514467846231755954196461235635346250483926500165079600341794603695005677525075219095572
private theorem p154_ok : checkP 7860963469 8168954951 25 p154 = true := by decide
private def p155 : ℕ := 448661375961956698986072948339035650280960816184285851868107358151752885446877556194228642858878915103036008916896500060097685134850437687435330444039158683211660218641226435597322
private theorem p155_ok : checkP 8168954951 8489013829 25 p155 = true := by decide
private def p156 : ℕ := 17492459379335481570912095037876798806332449312989959488600745107983712685603320901337059725828060757445560639163149922503323443125242390742282648444563002149025477924672220791306
private theorem p156_ok : checkP 8489013829 8821611913 25 p156 = true := by decide
private def p157 : ℕ := 717132031020726946697522212880960803108222021464851597328345732461950720935389835563674300279460499879588611688316894588228760923940063180665951050678423088639774956024691448502283
private theorem p157_ok : checkP 8821611913 9167241749 25 p157 = true := by decide
private def p158 : ℕ := 871822354125631061042603625254586698845247066277162600334679841247738670672214439591564347479659384977592872106399984046749154873376291654222241959185951021137284820390340532856846
private theorem p158_ok : checkP 9167241749 9526413107 25 p158 = true := by decide
private def p159 : ℕ := 122331357106878203161386021570396822308795882299161618094533852443270440387503432254962213769981839753895161043362239337840968750590965545995171996608106580036741321211444530911259
private theorem p159_ok : checkP 9526413107 9899656873 25 p159 = true := by decide
private def p160 : ℕ := 49899183019003801005630566215614828313860211402807946133052245588547767977940399166431729261033224496474485446188151437829098779485342071183985552912705815952474015100889775689780
private theorem p160_ok : checkP 9899656873 10287524393 25 p160 = true := by decide
private def p161 : ℕ := 231371061525263029470458410984846995111667220860014118130794886927046879384543084127380219174269994121193151004388374807154145662581718848856013089387473358662268190913635365269777
private theorem p161_ok : checkP 10287524393 10690588189 25 p161 = true := by decide
private def p162 : ℕ := 247132469662406729138357394958036196844139947156276173992667611729814048694508448014860393506910981582903097698309852010554802157916297642241339453994679499911296557170742450555716
private theorem p162_ok : checkP 10690588189 11109444559 25 p162 = true := by decide
private def p163 : ℕ := 525657311384151237118705126602554510513184731181916179042644979226267073583320203494561284337888308265188750234225385970779899881436499448736410511789597418186850944972907648080672
private theorem p163_ok : checkP 11109444559 11544711389 25 p163 = true := by decide
private def p164 : ℕ := 1575137513503294578370399502235318951708872244930552276731192761832095254749901472861836536226461882862446542975334070012385412944502261914751531774022892402470522310301978110027026
private theorem p164_ok : checkP 11544711389 11997032759 25 p164 = true := by decide
private def p165 : ℕ := 124927600923648017215724136785043862202168911656177451618307225674783210016268412607820199507451937871912221788648361451780489887302820914851979272748308554478123830006121215472408
private theorem p165_ok : checkP 11997032759 12467075267 25 p165 = true := by decide
private def p166 : ℕ := 372051955502318326660213818951528593669842534039842748524470031053835682897139140413501384971269714553197804157372698339696944271043845286587793977659057651128629862931126808930067
private theorem p166_ok : checkP 12467075267 12955534073 25 p166 = true := by decide
private def p167 : ℕ := 210537397397267254941168679200942902253398566089948022822909603951389104220557853156903496689381660941279159866338288650473983556049226439131264696386145228179411495197459842454804
private theorem p167_ok : checkP 12955534073 13463131151 25 p167 = true := by decide
private def p168 : ℕ := 714786362374266835983000114478295163042962940120579645575198676391240667216623142605728247228332211291880515430629607243790285987614030988403383489211356559977608955410297376563205
private theorem p168_ok : checkP 13463131151 13990615747 25 p168 = true := by decide
private def p169 : ℕ := 198144555819242075815582968571297116777782568570029685903966006383591457726677754955664996715181381070752901169643831689546739221191413874023576597891207840742909507482863899008531
private theorem p169_ok : checkP 13990615747 14538767083 25 p169 = true := by decide
private def p170 : ℕ := 1074805024252654174647131352184392859521784529680434360734944184067096321171921641827445733144441423644168320908023193774709683696047992903930546226528194039593365200072188856005962
private theorem p170_ok : checkP 14538767083 15108395051 25 p170 = true := by decide
private def p171 : ℕ := 117265134039905419174717363614243315351045181987901014027641110857265012819162403215473469531590494380333703420066426080301240935318789660574947897878157130278448491064316439703826
private theorem p171_ok : checkP 15108395051 15700341113 25 p171 = true := by decide
private def p172 : ℕ := 42363991326139084410976463605443384800139382025044966238670052345405538313026400328700283959495878412440015205388286825080529734035820390968842692687835019621270137010372080776193
private theorem p172_ok : checkP 15700341113 16315479679 25 p172 = true := by decide
private def p173 : ℕ := 56865223197331044304471948389628432318356183379185064540298242252856628754081972730876033525146336113313738211344436767737161926132231432128269908158823175028831494098994615023890
private theorem p173_ok : checkP 16315479679 16954719533 25 p173 = true := by decide
private def p174 : ℕ := 59016507305531191929796217868665440618474664417795753303386860802
private theorem p174_ok : checkP 16954719533 17190926437 9 p174 = true := by decide

-- =============================================================================
-- SECTION 5: BALANCED BINARY ASSEMBLY OF FULL LADDER 1 ([2^17, 2^34))
-- =============================================================================

private theorem l1_blk0 {x : ℕ} (hlo : 131072 ≤ x) (hhi : x < 432323) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 236701 with hhi | hlo
  · rcases lt_or_ge x 175759 with hhi | hlo
    · rcases lt_or_ge x 151609 with hhi | hlo
      · rcases lt_or_ge x 140939 with hhi | hlo
        · exact checkS_sound s0_ok hlo hhi
        · exact checkS_sound s1_ok hlo hhi
      · rcases lt_or_ge x 163309 with hhi | hlo
        · exact checkS_sound s2_ok hlo hhi
        · exact checkS_sound s3_ok hlo hhi
    · rcases lt_or_ge x 203921 with hhi | hlo
      · rcases lt_or_ge x 189353 with hhi | hlo
        · exact checkS_sound s4_ok hlo hhi
        · exact checkS_sound s5_ok hlo hhi
      · rcases lt_or_ge x 219613 with hhi | hlo
        · exact checkS_sound s6_ok hlo hhi
        · exact checkS_sound s7_ok hlo hhi
  · rcases lt_or_ge x 319519 with hhi | hlo
    · rcases lt_or_ge x 274871 with hhi | hlo
      · rcases lt_or_ge x 255053 with hhi | hlo
        · exact checkS_sound s8_ok hlo hhi
        · exact checkS_sound s9_ok hlo hhi
      · rcases lt_or_ge x 296363 with hhi | hlo
        · exact checkS_sound s10_ok hlo hhi
        · exact checkS_sound s11_ok hlo hhi
    · rcases lt_or_ge x 371513 with hhi | hlo
      · rcases lt_or_ge x 344543 with hhi | hlo
        · exact checkS_sound s12_ok hlo hhi
        · exact checkS_sound s13_ok hlo hhi
      · rcases lt_or_ge x 400759 with hhi | hlo
        · exact checkS_sound s14_ok hlo hhi
        · exact checkS_sound s15_ok hlo hhi

private theorem l1_blk1 {x : ℕ} (hlo : 432323 ≤ x) (hhi : x < 1461329) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 793519 with hhi | hlo
  · rcases lt_or_ge x 585619 with hhi | hlo
    · rcases lt_or_ge x 503159 with hhi | hlo
      · rcases lt_or_ge x 466423 with hhi | hlo
        · exact checkS_sound s16_ok hlo hhi
        · exact checkS_sound s17_ok hlo hhi
      · rcases lt_or_ge x 542783 with hhi | hlo
        · exact checkS_sound s18_ok hlo hhi
        · exact checkS_sound s19_ok hlo hhi
    · rcases lt_or_ge x 681539 with hhi | hlo
      · rcases lt_or_ge x 631681 with hhi | hlo
        · exact checkS_sound s20_ok hlo hhi
        · exact checkS_sound s21_ok hlo hhi
      · rcases lt_or_ge x 735391 with hhi | hlo
        · exact checkS_sound s22_ok hlo hhi
        · exact checkS_sound s23_ok hlo hhi
  · rcases lt_or_ge x 1076401 with hhi | hlo
    · rcases lt_or_ge x 924059 with hhi | hlo
      · rcases lt_or_ge x 856241 with hhi | hlo
        · exact checkS_sound s24_ok hlo hhi
        · exact checkS_sound s25_ok hlo hhi
      · rcases lt_or_ge x 997333 with hhi | hlo
        · exact checkS_sound s26_ok hlo hhi
        · exact checkS_sound s27_ok hlo hhi
    · rcases lt_or_ge x 1254031 with hhi | hlo
      · rcases lt_or_ge x 1161893 with hhi | hlo
        · exact checkS_sound s28_ok hlo hhi
        · exact checkS_sound s29_ok hlo hhi
      · rcases lt_or_ge x 1353641 with hhi | hlo
        · exact checkS_sound s30_ok hlo hhi
        · exact checkS_sound s31_ok hlo hhi

private theorem l1_blk2 {x : ℕ} (hlo : 1461329 ≤ x) (hhi : x < 4979071) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 2696051 with hhi | hlo
  · rcases lt_or_ge x 1984471 with hhi | hlo
    · rcases lt_or_ge x 1702801 with hhi | hlo
      · rcases lt_or_ge x 1577357 with hhi | hlo
        · exact checkS_sound s32_ok hlo hhi
        · exact checkS_sound s33_ok hlo hhi
      · rcases lt_or_ge x 1838299 with hhi | hlo
        · exact checkS_sound s34_ok hlo hhi
        · exact checkS_sound s35_ok hlo hhi
    · rcases lt_or_ge x 2312923 with hhi | hlo
      · rcases lt_or_ge x 2142499 with hhi | hlo
        · exact checkS_sound s36_ok hlo hhi
        · exact checkS_sound s37_ok hlo hhi
      · rcases lt_or_ge x 2497067 with hhi | hlo
        · exact checkS_sound s38_ok hlo hhi
        · exact checkS_sound s39_ok hlo hhi
  · rcases lt_or_ge x 3663271 with hhi | hlo
    · rcases lt_or_ge x 3142547 with hhi | hlo
      · rcases lt_or_ge x 2910641 with hhi | hlo
        · exact checkS_sound s40_ok hlo hhi
        · exact checkS_sound s41_ok hlo hhi
      · rcases lt_or_ge x 3392941 with hhi | hlo
        · exact checkS_sound s42_ok hlo hhi
        · exact checkS_sound s43_ok hlo hhi
    · rcases lt_or_ge x 4270703 with hhi | hlo
      · rcases lt_or_ge x 3955319 with hhi | hlo
        · exact checkS_sound s44_ok hlo hhi
        · exact checkS_sound s45_ok hlo hhi
      · rcases lt_or_ge x 4611307 with hhi | hlo
        · exact checkS_sound s46_ok hlo hhi
        · exact checkS_sound s47_ok hlo hhi

private theorem l1_blk3 {x : ℕ} (hlo : 4979071 ≤ x) (hhi : x < 17009743) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 9200981 with hhi | hlo
  · rcases lt_or_ge x 6767963 with hhi | hlo
    · rcases lt_or_ge x 5804807 with hhi | hlo
      · rcases lt_or_ge x 5376167 with hhi | hlo
        · exact checkS_sound s48_ok hlo hhi
        · exact checkS_sound s49_ok hlo hhi
      · rcases lt_or_ge x 6267923 with hhi | hlo
        · exact checkS_sound s50_ok hlo hhi
        · exact checkS_sound s51_ok hlo hhi
    · rcases lt_or_ge x 7891141 with hhi | hlo
      · rcases lt_or_ge x 7307941 with hhi | hlo
        · exact checkS_sound s52_ok hlo hhi
        · exact checkS_sound s53_ok hlo hhi
      · rcases lt_or_ge x 8520887 with hhi | hlo
        · exact checkS_sound s54_ok hlo hhi
        · exact checkS_sound s55_ok hlo hhi
  · rcases lt_or_ge x 12510023 with hhi | hlo
    · rcases lt_or_ge x 10728611 with hhi | hlo
      · rcases lt_or_ge x 9935503 with hhi | hlo
        · exact checkS_sound s56_ok hlo hhi
        · exact checkS_sound s57_ok hlo hhi
      · rcases lt_or_ge x 11585129 with hhi | hlo
        · exact checkS_sound s58_ok hlo hhi
        · exact checkS_sound s59_ok hlo hhi
    · rcases lt_or_ge x 14587439 with hhi | hlo
      · rcases lt_or_ge x 13508879 with hhi | hlo
        · exact checkS_sound s60_ok hlo hhi
        · exact checkS_sound s61_ok hlo hhi
      · rcases lt_or_ge x 15752207 with hhi | hlo
        · exact checkS_sound s62_ok hlo hhi
        · exact checkS_sound s63_ok hlo hhi

private theorem l1_blk4 {x : ℕ} (hlo : 17009743 ≤ x) (hhi : x < 34857883) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 25635803 with hhi | hlo
  · rcases lt_or_ge x 21985031 with hhi | hlo
    · rcases lt_or_ge x 19834429 with hhi | hlo
      · rcases lt_or_ge x 18367907 with hhi | hlo
        · exact checkS_sound s64_ok hlo hhi
        · exact checkS_sound s65_ok hlo hhi
      · rcases lt_or_ge x 21156661 with hhi | hlo
        · exact checkS_sound s66_ok hlo hhi
        · exact checkP_sound p0_ok hlo hhi
    · rcases lt_or_ge x 23740261 with hhi | hlo
      · rcases lt_or_ge x 22846003 with hhi | hlo
        · exact checkP_sound p1_ok hlo hhi
        · exact checkP_sound p2_ok hlo hhi
      · rcases lt_or_ge x 24669767 with hhi | hlo
        · exact checkP_sound p3_ok hlo hhi
        · exact checkP_sound p4_ok hlo hhi
  · rcases lt_or_ge x 29893121 with hhi | hlo
    · rcases lt_or_ge x 27682663 with hhi | hlo
      · rcases lt_or_ge x 26639479 with hhi | hlo
        · exact checkP_sound p5_ok hlo hhi
        · exact checkP_sound p6_ok hlo hhi
      · rcases lt_or_ge x 28766519 with hhi | hlo
        · exact checkP_sound p7_ok hlo hhi
        · exact checkP_sound p8_ok hlo hhi
    · rcases lt_or_ge x 32280137 with hhi | hlo
      · rcases lt_or_ge x 31063751 with hhi | hlo
        · exact checkP_sound p9_ok hlo hhi
        · exact checkP_sound p10_ok hlo hhi
      · rcases lt_or_ge x 33544267 with hhi | hlo
        · exact checkP_sound p11_ok hlo hhi
        · exact checkP_sound p12_ok hlo hhi

private theorem l1_blk5 {x : ℕ} (hlo : 34857883 ≤ x) (hhi : x < 64455949) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 47400173 with hhi | hlo
  · rcases lt_or_ge x 40648039 with hhi | hlo
    · rcases lt_or_ge x 37641743 with hhi | hlo
      · rcases lt_or_ge x 36223223 with hhi | hlo
        · exact checkP_sound p13_ok hlo hhi
        · exact checkP_sound p14_ok hlo hhi
      · rcases lt_or_ge x 39115943 with hhi | hlo
        · exact checkP_sound p15_ok hlo hhi
        · exact checkP_sound p16_ok hlo hhi
    · rcases lt_or_ge x 43894463 with hhi | hlo
      · rcases lt_or_ge x 42239969 with hhi | hlo
        · exact checkP_sound p17_ok hlo hhi
        · exact checkP_sound p18_ok hlo hhi
      · rcases lt_or_ge x 45613559 with hhi | hlo
        · exact checkP_sound p19_ok hlo hhi
        · exact checkP_sound p20_ok hlo hhi
  · rcases lt_or_ge x 55273529 with hhi | hlo
    · rcases lt_or_ge x 51186071 with hhi | hlo
      · rcases lt_or_ge x 49256959 with hhi | hlo
        · exact checkP_sound p21_ok hlo hhi
        · exact checkP_sound p22_ok hlo hhi
      · rcases lt_or_ge x 53190547 with hhi | hlo
        · exact checkP_sound p23_ok hlo hhi
        · exact checkP_sound p24_ok hlo hhi
    · rcases lt_or_ge x 59688389 with hhi | hlo
      · rcases lt_or_ge x 57438523 with hhi | hlo
        · exact checkP_sound p25_ok hlo hhi
        · exact checkP_sound p26_ok hlo hhi
      · rcases lt_or_ge x 62026301 with hhi | hlo
        · exact checkP_sound p27_ok hlo hhi
        · exact checkP_sound p28_ok hlo hhi

private theorem l1_blk6 {x : ℕ} (hlo : 64455949 ≤ x) (hhi : x < 119195053) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 87651127 with hhi | hlo
  · rcases lt_or_ge x 75163769 with hhi | hlo
    · rcases lt_or_ge x 69604217 with hhi | hlo
      · rcases lt_or_ge x 66980513 with hhi | hlo
        · exact checkP_sound p29_ok hlo hhi
        · exact checkP_sound p30_ok hlo hhi
      · rcases lt_or_ge x 72330673 with hhi | hlo
        · exact checkP_sound p31_ok hlo hhi
        · exact checkP_sound p32_ok hlo hhi
    · rcases lt_or_ge x 81167629 with hhi | hlo
      · rcases lt_or_ge x 78107929 with hhi | hlo
        · exact checkP_sound p33_ok hlo hhi
        · exact checkP_sound p34_ok hlo hhi
      · rcases lt_or_ge x 84347147 with hhi | hlo
        · exact checkP_sound p35_ok hlo hhi
        · exact checkP_sound p36_ok hlo hhi
  · rcases lt_or_ge x 102213113 with hhi | hlo
    · rcases lt_or_ge x 94652431 with hhi | hlo
      · rcases lt_or_ge x 91084519 with hhi | hlo
        · exact checkP_sound p37_ok hlo hhi
        · exact checkP_sound p38_ok hlo hhi
      · rcases lt_or_ge x 98360299 with hhi | hlo
        · exact checkP_sound p39_ok hlo hhi
        · exact checkP_sound p40_ok hlo hhi
    · rcases lt_or_ge x 110377541 with hhi | hlo
      · rcases lt_or_ge x 106216883 with hhi | hlo
        · exact checkP_sound p41_ok hlo hhi
        · exact checkP_sound p42_ok hlo hhi
      · rcases lt_or_ge x 114701693 with hhi | hlo
        · exact checkP_sound p43_ok hlo hhi
        · exact checkP_sound p44_ok hlo hhi

private theorem l1_blk7 {x : ℕ} (hlo : 119195053 ≤ x) (hhi : x < 220433923) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 162093713 with hhi | hlo
  · rcases lt_or_ge x 138999199 with hhi | hlo
    · rcases lt_or_ge x 128717011 with hhi | hlo
      · rcases lt_or_ge x 123864617 with hhi | hlo
        · exact checkP_sound p45_ok hlo hhi
        · exact checkP_sound p46_ok hlo hhi
      · rcases lt_or_ge x 133759201 with hhi | hlo
        · exact checkP_sound p47_ok hlo hhi
        · exact checkP_sound p48_ok hlo hhi
    · rcases lt_or_ge x 150102863 with hhi | hlo
      · rcases lt_or_ge x 144444383 with hhi | hlo
        · exact checkP_sound p49_ok hlo hhi
        · exact checkP_sound p50_ok hlo hhi
      · rcases lt_or_ge x 155983129 with hhi | hlo
        · exact checkP_sound p51_ok hlo hhi
        · exact checkP_sound p52_ok hlo hhi
  · rcases lt_or_ge x 189026017 with hhi | hlo
    · rcases lt_or_ge x 175042451 with hhi | hlo
      · rcases lt_or_ge x 168443489 with hhi | hlo
        · exact checkP_sound p53_ok hlo hhi
        · exact checkP_sound p54_ok hlo hhi
      · rcases lt_or_ge x 181900079 with hhi | hlo
        · exact checkP_sound p55_ok hlo hhi
        · exact checkP_sound p56_ok hlo hhi
    · rcases lt_or_ge x 204126697 with hhi | hlo
      · rcases lt_or_ge x 196431427 with hhi | hlo
        · exact checkP_sound p57_ok hlo hhi
        · exact checkP_sound p58_ok hlo hhi
      · rcases lt_or_ge x 212123507 with hhi | hlo
        · exact checkP_sound p59_ok hlo hhi
        · exact checkP_sound p60_ok hlo hhi

private theorem l1_blk8 {x : ℕ} (hlo : 220433923 ≤ x) (hhi : x < 407673349) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 299774521 with hhi | hlo
  · rcases lt_or_ge x 257060957 with hhi | hlo
    · rcases lt_or_ge x 238043881 with hhi | hlo
      · rcases lt_or_ge x 229069853 with hhi | hlo
        · exact checkP_sound p61_ok hlo hhi
        · exact checkP_sound p62_ok hlo hhi
      · rcases lt_or_ge x 247369597 with hhi | hlo
        · exact checkP_sound p63_ok hlo hhi
        · exact checkP_sound p64_ok hlo hhi
    · rcases lt_or_ge x 277597223 with hhi | hlo
      · rcases lt_or_ge x 267131911 with hhi | hlo
        · exact checkP_sound p65_ok hlo hhi
        · exact checkP_sound p66_ok hlo hhi
      · rcases lt_or_ge x 288473021 with hhi | hlo
        · exact checkP_sound p67_ok hlo hhi
        · exact checkP_sound p68_ok hlo hhi
  · rcases lt_or_ge x 349585367 with hhi | hlo
    · rcases lt_or_ge x 323723161 with hhi | hlo
      · rcases lt_or_ge x 311518663 with hhi | hlo
        · exact checkP_sound p69_ok hlo hhi
        · exact checkP_sound p70_ok hlo hhi
      · rcases lt_or_ge x 336405833 with hhi | hlo
        · exact checkP_sound p71_ok hlo hhi
        · exact checkP_sound p72_ok hlo hhi
    · rcases lt_or_ge x 377513419 with hhi | hlo
      · rcases lt_or_ge x 363281363 with hhi | hlo
        · exact checkP_sound p73_ok hlo hhi
        · exact checkP_sound p74_ok hlo hhi
      · rcases lt_or_ge x 392303609 with hhi | hlo
        · exact checkP_sound p75_ok hlo hhi
        · exact checkP_sound p76_ok hlo hhi

private theorem l1_blk9 {x : ℕ} (hlo : 407673349 ≤ x) (hhi : x < 753967363) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 554410643 with hhi | hlo
  · rcases lt_or_ge x 475413097 with hhi | hlo
    · rcases lt_or_ge x 440242723 with hhi | hlo
      · rcases lt_or_ge x 423645217 with hhi | hlo
        · exact checkP_sound p77_ok hlo hhi
        · exact checkP_sound p78_ok hlo hhi
      · rcases lt_or_ge x 457489777 with hhi | hlo
        · exact checkP_sound p79_ok hlo hhi
        · exact checkP_sound p80_ok hlo hhi
    · rcases lt_or_ge x 513394463 with hhi | hlo
      · rcases lt_or_ge x 494039123 with hhi | hlo
        · exact checkP_sound p81_ok hlo hhi
        · exact checkP_sound p82_ok hlo hhi
      · rcases lt_or_ge x 533508511 with hhi | hlo
        · exact checkP_sound p83_ok hlo hhi
        · exact checkP_sound p84_ok hlo hhi
  · rcases lt_or_ge x 646534619 with hhi | hlo
    · rcases lt_or_ge x 598703407 with hhi | hlo
      · rcases lt_or_ge x 576131447 with hhi | hlo
        · exact checkP_sound p85_ok hlo hhi
        · exact checkP_sound p86_ok hlo hhi
      · rcases lt_or_ge x 622159397 with hhi | hlo
        · exact checkP_sound p87_ok hlo hhi
        · exact checkP_sound p88_ok hlo hhi
    · rcases lt_or_ge x 698187277 with hhi | hlo
      · rcases lt_or_ge x 671864873 with hhi | hlo
        · exact checkP_sound p89_ok hlo hhi
        · exact checkP_sound p90_ok hlo hhi
      · rcases lt_or_ge x 725541407 with hhi | hlo
        · exact checkP_sound p91_ok hlo hhi
        · exact checkP_sound p92_ok hlo hhi

private theorem l1_blk10 {x : ℕ} (hlo : 753967363 ≤ x) (hhi : x < 1394433779) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 1025356313 with hhi | hlo
  · rcases lt_or_ge x 879252337 with hhi | hlo
    · rcases lt_or_ge x 814203367 with hhi | hlo
      · rcases lt_or_ge x 783506663 with hhi | hlo
        · exact checkP_sound p93_ok hlo hhi
        · exact checkP_sound p94_ok hlo hhi
      · rcases lt_or_ge x 846102779 with hhi | hlo
        · exact checkP_sound p95_ok hlo hhi
        · exact checkP_sound p96_ok hlo hhi
    · rcases lt_or_ge x 949497781 with hhi | hlo
      · rcases lt_or_ge x 913700149 with hhi | hlo
        · exact checkP_sound p97_ok hlo hhi
        · exact checkP_sound p98_ok hlo hhi
      · rcases lt_or_ge x 986698429 with hhi | hlo
        · exact checkP_sound p99_ok hlo hhi
        · exact checkP_sound p100_ok hlo hhi
  · rcases lt_or_ge x 1195738807 with hhi | hlo
    · rcases lt_or_ge x 1107274871 with hhi | hlo
      · rcases lt_or_ge x 1065528769 with hhi | hlo
        · exact checkP_sound p101_ok hlo hhi
        · exact checkP_sound p102_ok hlo hhi
      · rcases lt_or_ge x 1150657147 with hhi | hlo
        · exact checkP_sound p103_ok hlo hhi
        · exact checkP_sound p104_ok hlo hhi
    · rcases lt_or_ge x 1291269989 with hhi | hlo
      · rcases lt_or_ge x 1242586727 with hhi | hlo
        · exact checkP_sound p105_ok hlo hhi
        · exact checkP_sound p106_ok hlo hhi
      · rcases lt_or_ge x 1341860783 with hhi | hlo
        · exact checkP_sound p107_ok hlo hhi
        · exact checkP_sound p108_ok hlo hhi

private theorem l1_blk11 {x : ℕ} (hlo : 1394433779 ≤ x) (hhi : x < 2578970393) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 1896364703 with hhi | hlo
  · rcases lt_or_ge x 1626146861 with hhi | hlo
    · rcases lt_or_ge x 1505839879 with hhi | hlo
      · rcases lt_or_ge x 1449066763 with hhi | hlo
        · exact checkP_sound p109_ok hlo hhi
        · exact checkP_sound p110_ok hlo hhi
      · rcases lt_or_ge x 1564837717 with hhi | hlo
        · exact checkP_sound p111_ok hlo hhi
        · exact checkP_sound p112_ok hlo hhi
    · rcases lt_or_ge x 1756065581 with hhi | hlo
      · rcases lt_or_ge x 1689858031 with hhi | hlo
        · exact checkP_sound p113_ok hlo hhi
        · exact checkP_sound p114_ok hlo hhi
      · rcases lt_or_ge x 1824867439 with hhi | hlo
        · exact checkP_sound p115_ok hlo hhi
        · exact checkP_sound p116_ok hlo hhi
  · rcases lt_or_ge x 2211485431 with hhi | hlo
    · rcases lt_or_ge x 2047872187 with hhi | hlo
      · rcases lt_or_ge x 1970662769 with hhi | hlo
        · exact checkP_sound p117_ok hlo hhi
        · exact checkP_sound p118_ok hlo hhi
      · rcases lt_or_ge x 2128107077 with hhi | hlo
        · exact checkP_sound p119_ok hlo hhi
        · exact checkP_sound p120_ok hlo hhi
    · rcases lt_or_ge x 2388170027 with hhi | hlo
      · rcases lt_or_ge x 2298130127 with hhi | hlo
        · exact checkP_sound p121_ok hlo hhi
        · exact checkP_sound p122_ok hlo hhi
      · rcases lt_or_ge x 2481737021 with hhi | hlo
        · exact checkP_sound p123_ok hlo hhi
        · exact checkP_sound p124_ok hlo hhi

private theorem l1_blk12 {x : ℕ} (hlo : 2578970393 ≤ x) (hhi : x < 4769761037) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 3507285913 with hhi | hlo
  · rcases lt_or_ge x 3007521691 with hhi | hlo
    · rcases lt_or_ge x 2785015187 with hhi | hlo
      · rcases lt_or_ge x 2680013183 with hhi | hlo
        · exact checkP_sound p125_ok hlo hhi
        · exact checkP_sound p126_ok hlo hhi
      · rcases lt_or_ge x 2894131003 with hhi | hlo
        · exact checkP_sound p127_ok hlo hhi
        · exact checkP_sound p128_ok hlo hhi
    · rcases lt_or_ge x 3247805063 with hhi | hlo
      · rcases lt_or_ge x 3125355047 with hhi | hlo
        · exact checkP_sound p129_ok hlo hhi
        · exact checkP_sound p130_ok hlo hhi
      · rcases lt_or_ge x 3375052693 with hhi | hlo
        · exact checkP_sound p131_ok hlo hhi
        · exact checkP_sound p132_ok hlo hhi
  · rcases lt_or_ge x 4090099379 with hhi | hlo
    · rcases lt_or_ge x 3787498829 with hhi | hlo
      · rcases lt_or_ge x 3644700523 with hhi | hlo
        · exact checkP_sound p133_ok hlo hhi
        · exact checkP_sound p134_ok hlo hhi
      · rcases lt_or_ge x 3935892349 with hhi | hlo
        · exact checkP_sound p135_ok hlo hhi
        · exact checkP_sound p136_ok hlo hhi
    · rcases lt_or_ge x 4416876083 with hhi | hlo
      · rcases lt_or_ge x 4250348149 with hhi | hlo
        · exact checkP_sound p137_ok hlo hhi
        · exact checkP_sound p138_ok hlo hhi
      · rcases lt_or_ge x 4589928619 with hhi | hlo
        · exact checkP_sound p139_ok hlo hhi
        · exact checkP_sound p140_ok hlo hhi

private theorem l1_blk13 {x : ℕ} (hlo : 4769761037 ≤ x) (hhi : x < 8821611913) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 6486676169 with hhi | hlo
  · rcases lt_or_ge x 5562363463 with hhi | hlo
    · rcases lt_or_ge x 5150839559 with hhi | hlo
      · rcases lt_or_ge x 4956639581 with hhi | hlo
        · exact checkP_sound p141_ok hlo hhi
        · exact checkP_sound p142_ok hlo hhi
      · rcases lt_or_ge x 5352647803 with hhi | hlo
        · exact checkP_sound p143_ok hlo hhi
        · exact checkP_sound p144_ok hlo hhi
    · rcases lt_or_ge x 6006766679 with hhi | hlo
      · rcases lt_or_ge x 5780295809 with hhi | hlo
        · exact checkP_sound p145_ok hlo hhi
        · exact checkP_sound p146_ok hlo hhi
      · rcases lt_or_ge x 6242111123 with hhi | hlo
        · exact checkP_sound p147_ok hlo hhi
        · exact checkP_sound p148_ok hlo hhi
  · rcases lt_or_ge x 7564584263 with hhi | hlo
    · rcases lt_or_ge x 7004927491 with hhi | hlo
      · rcases lt_or_ge x 6740823317 with hhi | hlo
        · exact checkP_sound p149_ok hlo hhi
        · exact checkP_sound p150_ok hlo hhi
      · rcases lt_or_ge x 7279379249 with hhi | hlo
        · exact checkP_sound p151_ok hlo hhi
        · exact checkP_sound p152_ok hlo hhi
    · rcases lt_or_ge x 8168954951 with hhi | hlo
      · rcases lt_or_ge x 7860963469 with hhi | hlo
        · exact checkP_sound p153_ok hlo hhi
        · exact checkP_sound p154_ok hlo hhi
      · rcases lt_or_ge x 8489013829 with hhi | hlo
        · exact checkP_sound p155_ok hlo hhi
        · exact checkP_sound p156_ok hlo hhi

private theorem l1_blk14 {x : ℕ} (hlo : 8821611913 ≤ x) (hhi : x < 16315479679) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 11997032759 with hhi | hlo
  · rcases lt_or_ge x 10287524393 with hhi | hlo
    · rcases lt_or_ge x 9526413107 with hhi | hlo
      · rcases lt_or_ge x 9167241749 with hhi | hlo
        · exact checkP_sound p157_ok hlo hhi
        · exact checkP_sound p158_ok hlo hhi
      · rcases lt_or_ge x 9899656873 with hhi | hlo
        · exact checkP_sound p159_ok hlo hhi
        · exact checkP_sound p160_ok hlo hhi
    · rcases lt_or_ge x 11109444559 with hhi | hlo
      · rcases lt_or_ge x 10690588189 with hhi | hlo
        · exact checkP_sound p161_ok hlo hhi
        · exact checkP_sound p162_ok hlo hhi
      · rcases lt_or_ge x 11544711389 with hhi | hlo
        · exact checkP_sound p163_ok hlo hhi
        · exact checkP_sound p164_ok hlo hhi
  · rcases lt_or_ge x 13990615747 with hhi | hlo
    · rcases lt_or_ge x 12955534073 with hhi | hlo
      · rcases lt_or_ge x 12467075267 with hhi | hlo
        · exact checkP_sound p165_ok hlo hhi
        · exact checkP_sound p166_ok hlo hhi
      · rcases lt_or_ge x 13463131151 with hhi | hlo
        · exact checkP_sound p167_ok hlo hhi
        · exact checkP_sound p168_ok hlo hhi
    · rcases lt_or_ge x 15108395051 with hhi | hlo
      · rcases lt_or_ge x 14538767083 with hhi | hlo
        · exact checkP_sound p169_ok hlo hhi
        · exact checkP_sound p170_ok hlo hhi
      · rcases lt_or_ge x 15700341113 with hhi | hlo
        · exact checkP_sound p171_ok hlo hhi
        · exact checkP_sound p172_ok hlo hhi

private theorem l1_blk15 {x : ℕ} (hlo : 16315479679 ≤ x) (hhi : x < 17190926437) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  rcases lt_or_ge x 16954719533 with hhi | hlo
  · exact checkP_sound p173_ok hlo hhi
  · exact checkP_sound p174_ok hlo hhi

private theorem exists_prime_in_651_650_full_ladder1 :
    ∀ x : ℕ, 2 ^ 17 ≤ x → x < 2 ^ 34 →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ 650 * p ≤ 651 * x := by
  intro x hlo hhi
  have hlo : 131072 ≤ x := by
    have h17 : (2 : ℕ) ^ 17 = 131072 := by decide
    omega
  have hhi : x < 17190926437 := by
    have htop : (2 : ℕ) ^ 34 ≤ 17190926437 := by decide
    exact lt_of_lt_of_le hhi htop
  rcases lt_or_ge x 220433923 with hhi | hlo
  · rcases lt_or_ge x 17009743 with hhi | hlo
    · rcases lt_or_ge x 1461329 with hhi | hlo
      · rcases lt_or_ge x 432323 with hhi | hlo
        · exact l1_blk0 hlo hhi
        · exact l1_blk1 hlo hhi
      · rcases lt_or_ge x 4979071 with hhi | hlo
        · exact l1_blk2 hlo hhi
        · exact l1_blk3 hlo hhi
    · rcases lt_or_ge x 64455949 with hhi | hlo
      · rcases lt_or_ge x 34857883 with hhi | hlo
        · exact l1_blk4 hlo hhi
        · exact l1_blk5 hlo hhi
      · rcases lt_or_ge x 119195053 with hhi | hlo
        · exact l1_blk6 hlo hhi
        · exact l1_blk7 hlo hhi
  · rcases lt_or_ge x 2578970393 with hhi | hlo
    · rcases lt_or_ge x 753967363 with hhi | hlo
      · rcases lt_or_ge x 407673349 with hhi | hlo
        · exact l1_blk8 hlo hhi
        · exact l1_blk9 hlo hhi
      · rcases lt_or_ge x 1394433779 with hhi | hlo
        · exact l1_blk10 hlo hhi
        · exact l1_blk11 hlo hhi
    · rcases lt_or_ge x 8821611913 with hhi | hlo
      · rcases lt_or_ge x 4769761037 with hhi | hlo
        · exact l1_blk12 hlo hhi
        · exact l1_blk13 hlo hhi
      · rcases lt_or_ge x 16315479679 with hhi | hlo
        · exact l1_blk14 hlo hhi
        · exact l1_blk15 hlo hhi

-- =============================================================================
-- SECTION 6: PRIME-POWER LIFT (r = 1, 2) AND [2^17, 2^68) CORRIDOR CLOSURE
-- =============================================================================

private theorem ladder_pow_chain_r1 {D A B x : ℕ}
    (hcover : ∀ y : ℕ, A ≤ y → y < B → ∃ p : ℕ, p.Prime ∧ y < p ∧ D * p ≤ (D + 1) * y)
    (hlo : A ≤ x) (hhi : x < B) :
    ∃ p : ℕ, p.Prime ∧ x < p ^ 1 ∧ D ^ 1 * p ^ 1 ≤ (D + 1) ^ 1 * x := by
  obtain ⟨p, hp, hgt, hle⟩ := hcover x hlo hhi
  exact ⟨p, hp, by simpa using hgt, by simpa using hle⟩

private theorem ladder_pow_chain_r2 {D A B x : ℕ}
    (hcover : ∀ y : ℕ, A ≤ y → y < B → ∃ p : ℕ, p.Prime ∧ y < p ∧ D * p ≤ (D + 1) * y)
    (hlo : A ^ 2 ≤ x) (hhi : x < B ^ 2) :
    ∃ p : ℕ, p.Prime ∧ x < p ^ 2 ∧ D ^ 2 * p ^ 2 ≤ (D + 1) ^ 2 * x := by
  set s := Nat.sqrt x
  have hs_lo : A ≤ s := Nat.le_sqrt.mpr (by simpa [sq] using hlo)
  have hs_hi : s < B := by
    by_contra hge
    have hBs : B ≤ s := by omega
    have hB2 : B * B ≤ s * s := Nat.mul_le_mul hBs hBs
    have hs2 : s * s ≤ x := Nat.sqrt_le x
    have hBsq : B ^ 2 = B * B := sq B
    omega
  obtain ⟨p, hp, hgt, hle⟩ := hcover s hs_lo hs_hi
  have hx_lt_p2 : x < p ^ 2 := by
    by_contra hge
    have hp2_le : p * p ≤ x := by
      have hpsq : p ^ 2 = p * p := sq p
      omega
    have hp_le_s : p ≤ s := Nat.le_sqrt.mpr hp2_le
    omega
  have hrat : D ^ 2 * p ^ 2 ≤ (D + 1) ^ 2 * x := by
    have hsq_le : (D * p) ^ 2 ≤ ((D + 1) * s) ^ 2 := Nat.pow_le_pow_left hle 2
    rw [mul_pow, mul_pow] at hsq_le
    have hs2 : s ^ 2 ≤ x := by
      rw [sq]
      exact Nat.sqrt_le x
    exact le_trans hsq_le (Nat.mul_le_mul_left ((D + 1) ^ 2) hs2)
  exact ⟨p, hp, hx_lt_p2, hrat⟩

private theorem ladder_pow_chain {D A B r x : ℕ}
    (hcover : ∀ y : ℕ, A ≤ y → y < B → ∃ p : ℕ, p.Prime ∧ y < p ∧ D * p ≤ (D + 1) * y)
    (hr : r = 1 ∨ r = 2) (hlo : A ^ r ≤ x) (hhi : x < B ^ r) :
    ∃ p : ℕ, p.Prime ∧ x < p ^ r ∧ D ^ r * p ^ r ≤ (D + 1) ^ r * x := by
  rcases hr with rfl | rfl
  · exact ladder_pow_chain_r1 hcover (by simpa using hlo) (by simpa using hhi)
  · exact ladder_pow_chain_r2 hcover hlo hhi

private theorem exists_prime_power_in_325_324_17_to_68 {m : ℕ}
    (hlo : 2 ^ 17 ≤ m) (hhi : m < 2 ^ 68) :
    ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ r ≤ 2 ∧ m < p ^ r ∧ 324 * p ^ r ≤ 325 * m := by
  rcases lt_or_ge m (2 ^ 34) with hlt | hge
  · obtain ⟨p, hp, hgt, hrat⟩ :=
      ladder_pow_chain exists_prime_in_651_650_full_ladder1 (Or.inl rfl)
        (by simpa using hlo) (by simpa using hlt)
    have h324 : 324 * p ^ 1 ≤ 325 * m := by
      simp only [pow_one] at hrat ⊢
      clear hlo hhi hlt
      omega
    exact ⟨p, 1, hp, le_refl 1, by decide, hgt, h324⟩
  · have hlo2 : (2 ^ 17) ^ 2 ≤ m := by
      rw [← pow_mul]
      exact hge
    have hhi2 : m < (2 ^ 34) ^ 2 := by
      rw [← pow_mul]
      exact hhi
    obtain ⟨p, hp, hgt, hrat⟩ :=
      ladder_pow_chain exists_prime_in_651_650_full_ladder1 (Or.inr rfl) hlo2 hhi2
    have h324 : 324 * p ^ 2 ≤ 325 * m := by
      have h650 : (650 : ℕ) ^ 2 = 422500 := by decide
      have h651 : (651 : ℕ) ^ 2 = 423801 := by decide
      rw [h650, h651] at hrat
      clear hlo hhi hge hlo2 hhi2
      omega
    exact ⟨p, 2, hp, by decide, le_refl 2, hgt, h324⟩

private theorem mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Finset.Ioc s (s + k)) : 0 < x := by
  simp only [Finset.mem_Ioc] at hx
  omega

private theorem lcmInterval_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff (s := Finset.Ioc s (s + k)) (f := id)).mp h0
  exact Nat.ne_of_gt (mem_Ioc_pos hx) (by simpa using hx0)

private theorem factorization_lcmInterval (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Finset.Ioc s (s + k)).sup (fun a => a.factorization p) := by
  unfold Finset.lcmInterval
  exact Finset.factorization_lcm (fun a ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private theorem lcmInterval_ne_of_prime_pow_in_Ioc {m n k p r : ℕ}
    (hk : 1 ≤ k) (hp : p.Prime) (hmem : p ^ r ∈ Finset.Ioc m (m + k)) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hpr_dvd_m : p ^ r ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact Finset.dvd_lcm hmem
  rw [heq] at hpr_dvd_m
  have hLn_pos : 0 < Finset.lcmInterval n k := lcmInterval_pos n k
  have hr_le : r ≤ (Finset.lcmInterval n k).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLn_pos)).mp hpr_dvd_m
  rw [factorization_lcmInterval n k p] at hr_le
  have hne_n : (Finset.Ioc n (n + k)).Nonempty := ⟨n + 1, by simp [Finset.mem_Ioc]; omega⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc n (n + k)) hne_n
    (fun a => a.factorization p)
  have hy_pos : 0 < y := mem_Ioc_pos hy_mem
  have hpr_y : p ^ r ∣ y :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mpr (by rw [← hy_eq]; exact hr_le)
  have hmem_b := Finset.mem_Ioc.mp hmem
  have hy_b := Finset.mem_Ioc.mp hy_mem
  have hle : p ^ r ≤ y := Nat.le_of_dvd hy_pos hpr_y
  omega

private theorem erdos677_no_collision_ladder1_17_to_68
    {k m n : ℕ} (hk : 131072 ≤ k) (hnm : n + k ≤ m) (hm_hi : m < 324 * k)
    (hm_hi68 : m < 2 ^ 68) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hm_lo17 : 2 ^ 17 ≤ m := by
    have h17 : (2 : ℕ) ^ 17 = 131072 := by decide
    clear hm_hi68
    omega
  obtain ⟨p, r, hp, _, _, hgt, hrat⟩ :=
    exists_prime_power_in_325_324_17_to_68 hm_lo17 hm_hi68
  have hle : p ^ r ≤ m + k := by
    clear hm_lo17 hm_hi68
    omega
  exact lcmInterval_ne_of_prime_pow_in_Ioc (by clear hm_lo17 hm_hi68; omega) hp
    (Finset.mem_Ioc.mpr ⟨hgt, hle⟩) hnm

-- =============================================================================
-- SECTION 7: PUBLIC OPEN FRONTIER REDUCTION HYPOTHESES AND MAIN THEOREM
-- =============================================================================

/-- Bounded-`m` residual (`2 ^ 68 ≤ m < 2 ^ 220`) inside
    `131072 ≤ k`, `n + k ≤ m < 324 * k`. -/
def H1 : Prop :=
  ∀ k m n : ℕ, 131072 ≤ k → n + k ≤ m → 2 ^ 68 ≤ m → m < 2 ^ 220 → m < 324 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Large-`m`, small-ratio residual (`2 ^ 220 ≤ m`, `m < 30 * k`) inside
    `131072 ≤ k`, `n + k ≤ m`. -/
def H2 : Prop :=
  ∀ k m n : ℕ, 131072 ≤ k → n + k ≤ m → 2 ^ 220 ≤ m → m < 30 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1.H1
  intro k m n hk131 hsep hm324 hdisj
  by_cases hm68 : m < 2 ^ 68
  · exact erdos677_no_collision_ladder1_17_to_68 hk131 hsep hm324 hm68
  · have hm_ge68 : 2 ^ 68 ≤ m := Nat.le_of_not_lt hm68
    by_cases hm220 : m < 2 ^ 220
    · exact h1 k m n hk131 hsep hm_ge68 hm220 hm324
    · have hm_ge220 : 2 ^ 220 ≤ m := Nat.le_of_not_lt hm220
      rcases hdisj with hm30 | hm_lt220
      · exact h2 k m n hk131 hsep hm_ge220 hm30
      · exact absurd hm_lt220 hm220

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1
