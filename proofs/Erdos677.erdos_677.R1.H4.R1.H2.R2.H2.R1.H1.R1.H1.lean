import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Open Frontier zero-subgoal proof leaf for OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1.H1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1.H1
-- FormalConjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 upstream leaf proof (`Erdos677.erdos_677.R1.H4.R1.H2.R2.H2.R1.H1.R1.H1`,
targeting `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1.H1`):

Unconditionally proves that for all `m n k : ℕ` with `29 <= k < 100`, `m < 324 * k`,
`n + k <= m`, and `(∀ p, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k)`, we have
`Finset.lcmInterval m k ≠ Finset.lcmInterval n k`.

Pure-`Nat` prime-ladder + two-prime gap-certificate proof with `decide +kernel`:
1. Since `29 <= k < 100`, `m < 324 * k`, and `n + k <= m`, we have `2 <= m < 32400`.
2. A greedy 861-prime ladder from `2` to `32443` covers `[2, 32400)` in 9 chunks of ~96 primes.
3. On 844 of the 860 steps `(a, b)`, `b <= a + max 29 (a / 324 + 1)`, so every `m in [a, b)`
   contains the prime `b` inside `(m, m + k]`, contradicting `b <= n + k <= m`.
4. On the remaining 16 prime gaps `(a, b)` below `10007` where `m + k < b` is possible,
   all valid `(k, m)` share the core interval `[b - 29, a + 29]` inside `(m, m + k]`,
   which supplies two certified primes `p1, p2` with `2 * p1 > b - 30` (forcing `p1 in (n, n + k]`)
   and no multiple of `p2` within `b - a - 2` of `p1` (contradicting `p2 | Finset.lcmInterval n k`).
5. Every chunk is verified directly in the Lean kernel by `decide +kernel`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_Proof

private lemma mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Finset.Ioc s (s + k)) : 0 < x := by
  simp only [Finset.mem_Ioc] at hx
  omega

private lemma lcmInterval_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff (s := Finset.Ioc s (s + k)) (f := id)).mp h0
  exact Nat.ne_of_gt (mem_Ioc_pos hx) (by simpa using hx0)

private lemma factorization_lcmInterval (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Finset.Ioc s (s + k)).sup (fun a => a.factorization p) := by
  unfold Finset.lcmInterval
  exact Finset.factorization_lcm (fun a ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private lemma prime_dvd_lcmInterval_iff {s k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    p ∣ Finset.lcmInterval s k ↔ ∃ y ∈ Finset.Ioc s (s + k), p ∣ y := by
  have hLpos : 0 < Finset.lcmInterval s k := lcmInterval_pos s k
  constructor
  · intro hdvd
    have h1 : p ^ 1 ∣ Finset.lcmInterval s k := by simpa using hdvd
    have he_le : 1 ≤ (Finset.lcmInterval s k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLpos)).mp h1
    rw [factorization_lcmInterval s k p] at he_le
    have hne : (Finset.Ioc s (s + k)).Nonempty :=
      ⟨s + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc s (s + k)) hne
      (fun a => a.factorization p)
    have hy_pos : 0 < y := mem_Ioc_pos hy_mem
    have hpy1 : p ^ 1 ∣ y :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mpr
        (by rw [← hy_eq]; exact he_le)
    exact ⟨y, hy_mem, by simpa using hpy1⟩
  · rintro ⟨y, hy_mem, hpy⟩
    exact dvd_trans hpy (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hy_mem)

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else noDivFrom n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else noDivFrom n 3 100

private lemma noDivFrom_sound (n : ℕ) :
    ∀ (fuel d : ℕ), noDivFrom n d fuel = true →
      d % 2 = 1 →
      n < (d + 2 * fuel) * (d + 2 * fuel) →
      ∀ j : ℕ, d ≤ j → j * j ≤ n → j % 2 = 1 → n % j ≠ 0
  | 0, d, _, _, hbound, j, hdj, hjn, _ => by
    have hsq : d * d ≤ j * j := Nat.mul_le_mul hdj hdj
    have h0 : d + 2 * 0 = d := by omega
    rw [h0] at hbound
    omega
  | fuel + 1, d, h, hd_odd, hbound, j, hdj, hjn, hj_odd => by
    simp only [noDivFrom] at h
    by_cases hlt : n < d * d
    · rw [if_pos hlt] at h
      have hsq : d * d ≤ j * j := Nat.mul_le_mul hdj hdj
      omega
    by_cases hdiv : n % d = 0
    · rw [if_neg hlt, if_pos hdiv] at h
      cases h
    rw [if_neg hlt, if_neg hdiv] at h
    · by_cases hjeq : j = d
      · subst hjeq
        exact hdiv
      · have hdj2 : d + 2 ≤ j := by omega
        have hbound' : n < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
          have heq : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
          rw [heq]
          exact hbound
        exact noDivFrom_sound n fuel (d + 2) h (by omega) hbound' j hdj2 hjn hj_odd

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 36000) (h : isPrimeFast n = true) :
    n.Prime := by
  simp only [isPrimeFast] at h
  by_cases hlt2 : n < 2
  · rw [if_pos hlt2] at h
    cases h
  by_cases heq2 : n = 2
  · subst heq2
    exact Nat.prime_two
  by_cases heven : n % 2 = 0
  · rw [if_neg hlt2, if_neg heq2, if_pos heven] at h
    cases h
  rw [if_neg hlt2, if_neg heq2, if_neg heven] at h
  · have hn3 : 3 ≤ n := by omega
    have hbound : n < (3 + 2 * 100) * (3 + 2 * 100) := by omega
    have hnodiv := noDivFrom_sound n 100 3 h (by omega) hbound
    set p := n.minFac with hp_def
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    by_cases hpeq : p = n
    · rw [← hpeq]
      exact hp_prime
    · exfalso
      rcases hp_dvd with ⟨q, hnq⟩
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hq2 : 2 ≤ q := by
        by_contra hqlt
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl
        · simp at hnq
          omega
        · simp at hnq
          exact hpeq hnq.symm
      have hp_le_q : p ≤ q :=
        Nat.minFac_le_of_dvd hq2 ⟨p, by rw [Nat.mul_comm]; exact hnq⟩
      have hpsq : p * p ≤ n := by
        calc p * p ≤ p * q := Nat.mul_le_mul_left p hp_le_q
          _ = n := hnq.symm
      by_cases hp_is_2 : p = 2
      · have h2dvd : 2 ∣ n := hp_is_2 ▸ Nat.minFac_dvd n
        exact heven (Nat.mod_eq_zero_of_dvd h2dvd)
      · have hp_odd : p % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
          · exfalso
            have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
            rcases hp_prime.eq_one_or_self_of_dvd 2 h2p with h21 | h2p_eq
            · omega
            · exact hp_is_2 h2p_eq.symm
          · exact h1
        have hnp : n % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
        exact hnodiv p (by omega) hpsq hp_odd hnp

private def gapList : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1327, 1361, 677, 1354, 449, 1347, 1),
  (4297, 4327, 2161, 4322, 1439, 4317, 1),
  (4831, 4861, 2423, 4846, 1619, 4857, 1),
  (5351, 5381, 2689, 5378, 1789, 5367, 1),
  (5591, 5623, 2803, 5606, 1873, 5619, 1),
  (5749, 5779, 2887, 5774, 1153, 5765, 2),
  (6491, 6521, 3259, 6518, 1303, 6515, 2),
  (6917, 6947, 3469, 6938, 2311, 6933, 1),
  (7253, 7283, 3637, 7274, 2423, 7269, 1),
  (7759, 7789, 3889, 7778, 2593, 7779, 1),
  (7963, 7993, 3989, 7978, 2663, 7989, 1),
  (8389, 8419, 4201, 8402, 2803, 8409, 1),
  (8467, 8501, 4243, 8486, 1699, 8495, 2),
  (8893, 8923, 4457, 8914, 2971, 8913, 1),
  (9551, 9587, 4789, 9578, 3191, 9573, 1),
  (9973, 10007, 4999, 9998, 3331, 9993, 1)
]

private def checkGapEntry (a b : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (ga, gb, p1, a1, p2, a2, q) := e
  decide (a = ga) && decide (b = gb) &&
  decide (a < b) && decide (b < 36000) &&
  isPrimeFast b && isPrimeFast p1 && isPrimeFast p2 &&
  decide (p1 < 36000) && decide (p2 < 36000) &&
  decide (b ≤ a1 + 29) && decide (a1 ≤ a + 29) &&
  decide (b ≤ a2 + 29) && decide (a2 ≤ a + 29) &&
  decide (a1 % p1 = 0) && decide (a2 % p2 = 0) &&
  decide (b < 2 * p1 + 30) &&
  decide (q * p2 + (b - a - 1) ≤ p1) &&
  decide (p1 + (b - a - 1) ≤ (q + 1) * p2)

private lemma gapEntry_sound {a b m n k : ℕ} {e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (h : checkGapEntry a b e = true)
    (hk29 : 29 ≤ k) (hm : n + k ≤ m) (ham : a ≤ m) (hmk_lt_b : m + k < b)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) : False := by
  rcases e with ⟨ga, gb, p1, a1, p2, a2, q⟩
  simp only [checkGapEntry, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨_, _, hab, _, _, hp1_b, hp2_b, hp1_36, hp2_36,
    ha1_lo, ha1_hi, ha2_lo, ha2_hi, hdvd1, hdvd2, h2p1, hq_lo, hq_hi⟩
  have hp1 : p1.Prime := isPrimeFast_sound hp1_36 hp1_b
  have hp2 : p2.Prime := isPrimeFast_sound hp2_36 hp2_b
  have ha1_mem : a1 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hp1_dvd : p1 ∣ Finset.lcmInterval n k := by
    rw [← heq]
    exact (prime_dvd_lcmInterval_iff (by omega) hp1).mpr
      ⟨a1, ha1_mem, Nat.dvd_of_mod_eq_zero hdvd1⟩
  obtain ⟨y1, hy1_mem, hp1_y1⟩ := (prime_dvd_lcmInterval_iff (by omega) hp1).mp hp1_dvd
  have hy1_bounds : n < y1 ∧ y1 ≤ n + k := Finset.mem_Ioc.mp hy1_mem
  rcases hp1_y1 with ⟨c1, hc1⟩
  have hc1_pos : 1 ≤ c1 := by
    by_contra hc0
    have h0 : c1 = 0 := by omega
    subst h0
    simp at hc1
    omega
  have hc1_lt2 : c1 < 2 := by
    by_contra hc2
    have hle : 2 * p1 ≤ p1 * c1 := by
      calc 2 * p1 = p1 * 2 := Nat.mul_comm 2 p1
        _ ≤ p1 * c1 := Nat.mul_le_mul_left p1 (by omega)
    omega
  have hy1_eq : y1 = p1 := by
    have h1 : c1 = 1 := by omega
    rw [hc1, h1, mul_one]
  have hp1_lo : n < p1 := hy1_eq ▸ hy1_bounds.1
  have hp1_hi : p1 ≤ n + k := hy1_eq ▸ hy1_bounds.2
  have ha2_mem : a2 ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hp2_dvd : p2 ∣ Finset.lcmInterval n k := by
    rw [← heq]
    exact (prime_dvd_lcmInterval_iff (by omega) hp2).mpr
      ⟨a2, ha2_mem, Nat.dvd_of_mod_eq_zero hdvd2⟩
  obtain ⟨y2, hy2_mem, hp2_y2⟩ := (prime_dvd_lcmInterval_iff (by omega) hp2).mp hp2_dvd
  have hy2_bounds : n < y2 ∧ y2 ≤ n + k := Finset.mem_Ioc.mp hy2_mem
  rcases hp2_y2 with ⟨c2, hc2⟩
  have hle_q : c2 ≤ q := by
    by_contra hgt
    have h1 : (q + 1) * p2 ≤ p2 * c2 := by
      calc (q + 1) * p2 = p2 * (q + 1) := Nat.mul_comm (q + 1) p2
        _ ≤ p2 * c2 := Nat.mul_le_mul_left p2 (by omega)
    omega
  have hgt_q : q < c2 := by
    by_contra hle
    have h1 : p2 * c2 ≤ q * p2 := by
      calc p2 * c2 ≤ p2 * q := Nat.mul_le_mul_left p2 (by omega)
        _ = q * p2 := Nat.mul_comm p2 q
    omega
  omega

private def checkStep (a b : ℕ) : Bool :=
  decide (a < b) && decide (b < 36000) && isPrimeFast b &&
    (decide (b ≤ a + 29) || decide (b ≤ a + (a / 324 + 1)) ||
      gapList.any (checkGapEntry a b))

private lemma checkStep_sound {a b m n k : ℕ}
    (h : checkStep a b = true)
    (hk29 : 29 ≤ k) (hm_lt : m < 324 * k) (hm : n + k ≤ m)
    (ham : a ≤ m) (hmb : m < b)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  simp only [checkStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    and_assoc, or_assoc] at h
  rcases h with ⟨hab, hb36, hb_prime_b, hbranch⟩
  have hb_prime : b.Prime := isPrimeFast_sound hb36 hb_prime_b
  by_cases hbk : b ≤ m + k
  · exfalso
    have hb_mem : b ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨hmb, hbk⟩
    have hb_dvd : b ∣ Finset.lcmInterval m k :=
      (prime_dvd_lcmInterval_iff (by omega) hb_prime).mpr ⟨b, hb_mem, dvd_refl b⟩
    have hb_le : b ≤ n + k := hsmooth b hb_prime hb_dvd
    omega
  · rcases hbranch with h29 | hdiv | hgap
    · omega
    · omega
    · rw [List.any_eq_true] at hgap
      rcases hgap with ⟨e, _, he⟩
      intro heq
      exact gapEntry_sound he hk29 hm ham (by omega) heq

private def checkChunk : ℕ → List ℕ → ℕ → Bool
  | cur, [], target => decide (target ≤ cur)
  | cur, b :: rest, target => checkStep cur b && checkChunk b rest target

private lemma checkChunk_sound :
    ∀ (xs : List ℕ) (cur target : ℕ),
      checkChunk cur xs target = true →
      ∀ (m n k : ℕ),
        29 ≤ k → m < 324 * k → n + k ≤ m →
        cur ≤ m → m < target →
        (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
        Finset.lcmInterval m k ≠ Finset.lcmInterval n k
  | [], cur, target, h, m, n, k, _, _, _, hcur, htarget, _ => by
    simp only [checkChunk, decide_eq_true_eq] at h
    omega
  | b :: rest, cur, target, h, m, n, k, hk29, hm_lt, hm, hcur, htarget, hsmooth => by
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases hmb : m < b
    · exact checkStep_sound h.1 hk29 hm_lt hm hcur hmb hsmooth
    · exact checkChunk_sound rest b target h.2 m n k hk29 hm_lt hm (by omega) htarget hsmooth

private def chunk0 : List ℕ :=
[
  31, 59, 83, 109, 137, 163, 191, 211, 239, 263, 283, 311,
  337, 359, 383, 409, 433, 461, 487, 509, 523, 547, 571, 599,
  619, 647, 673, 701, 727, 751, 773, 797, 823, 839, 863, 887,
  911, 937, 953, 977, 997, 1021, 1049, 1069, 1097, 1123, 1151, 1171,
  1193, 1217, 1237, 1259, 1283, 1307, 1327, 1361, 1381, 1409, 1433, 1459,
  1487, 1511, 1531, 1559, 1583, 1609, 1637, 1663, 1669, 1697, 1723, 1747,
  1759, 1787, 1811, 1831, 1847, 1873, 1901, 1913, 1933, 1951, 1979, 2003,
  2029, 2053, 2081, 2099, 2113, 2141, 2161, 2179, 2207, 2221, 2243, 2269
]
private lemma cert_chunk0 : checkChunk 2 chunk0 2269 = true := by
  decide +kernel
private def chunk1 : List ℕ :=
[
  2297, 2311, 2339, 2357, 2383, 2411, 2437, 2459, 2477, 2503, 2531, 2557,
  2579, 2593, 2621, 2647, 2671, 2699, 2719, 2741, 2767, 2791, 2819, 2843,
  2861, 2887, 2909, 2927, 2953, 2971, 2999, 3023, 3049, 3067, 3089, 3109,
  3137, 3163, 3191, 3217, 3229, 3257, 3271, 3299, 3323, 3347, 3373, 3391,
  3413, 3433, 3461, 3469, 3491, 3517, 3541, 3559, 3583, 3607, 3631, 3659,
  3677, 3701, 3727, 3739, 3767, 3793, 3821, 3847, 3863, 3889, 3917, 3943,
  3967, 3989, 4013, 4027, 4051, 4079, 4099, 4127, 4153, 4177, 4201, 4229,
  4253, 4273, 4297, 4327, 4349, 4373, 4397, 4423, 4451, 4463, 4483, 4507
]
private lemma cert_chunk1 : checkChunk 2269 chunk1 4507 = true := by
  decide +kernel
private def chunk2 : List ℕ :=
[
  4523, 4549, 4567, 4591, 4603, 4621, 4649, 4673, 4691, 4703, 4729, 4751,
  4759, 4787, 4813, 4831, 4861, 4889, 4909, 4937, 4957, 4973, 4999, 5023,
  5051, 5077, 5101, 5119, 5147, 5171, 5197, 5209, 5237, 5261, 5281, 5309,
  5333, 5351, 5381, 5407, 5431, 5449, 5477, 5503, 5531, 5557, 5581, 5591,
  5623, 5651, 5669, 5693, 5717, 5743, 5749, 5779, 5807, 5827, 5851, 5879,
  5903, 5927, 5953, 5981, 6007, 6029, 6053, 6079, 6101, 6121, 6143, 6163,
  6173, 6199, 6221, 6247, 6271, 6299, 6323, 6343, 6367, 6389, 6397, 6421,
  6449, 6473, 6491, 6521, 6547, 6571, 6599, 6619, 6637, 6661, 6689, 6709
]
private lemma cert_chunk2 : checkChunk 4507 chunk2 6709 = true := by
  decide +kernel
private def chunk3 : List ℕ :=
[
  6737, 6763, 6791, 6803, 6829, 6857, 6883, 6911, 6917, 6947, 6971, 6997,
  7019, 7043, 7069, 7079, 7103, 7129, 7151, 7177, 7193, 7219, 7247, 7253,
  7283, 7309, 7333, 7351, 7369, 7393, 7417, 7433, 7459, 7487, 7507, 7529,
  7549, 7577, 7603, 7621, 7649, 7673, 7699, 7727, 7753, 7759, 7789, 7817,
  7841, 7867, 7883, 7907, 7933, 7951, 7963, 7993, 8017, 8039, 8059, 8087,
  8111, 8123, 8147, 8171, 8191, 8219, 8243, 8269, 8297, 8317, 8329, 8353,
  8377, 8389, 8419, 8447, 8467, 8501, 8527, 8543, 8563, 8581, 8609, 8629,
  8647, 8669, 8693, 8719, 8747, 8761, 8783, 8807, 8831, 8849, 8867, 8893
]
private lemma cert_chunk3 : checkChunk 6709 chunk3 8893 = true := by
  decide +kernel
private def chunk4 : List ℕ :=
[
  8923, 8951, 8971, 8999, 9013, 9041, 9067, 9091, 9109, 9137, 9161, 9187,
  9209, 9227, 9241, 9257, 9283, 9311, 9337, 9349, 9377, 9403, 9433, 9463,
  9491, 9521, 9551, 9587, 9613, 9643, 9661, 9689, 9719, 9749, 9769, 9791,
  9817, 9839, 9859, 9887, 9907, 9931, 9949, 9973, 10007, 10037, 10067, 10099,
  10111, 10141, 10169, 10193, 10223, 10253, 10273, 10303, 10333, 10357, 10369, 10399,
  10429, 10459, 10487, 10513, 10531, 10559, 10589, 10613, 10639, 10667, 10691, 10723,
  10753, 10781, 10799, 10831, 10861, 10891, 10909, 10939, 10973, 11003, 11027, 11059,
  11093, 11119, 11149, 11177, 11197, 11213, 11243, 11273, 11299, 11329, 11353, 11383
]
private lemma cert_chunk4 : checkChunk 8893 chunk4 11383 = true := by
  decide +kernel
private def chunk5 : List ℕ :=
[
  11411, 11447, 11483, 11519, 11551, 11587, 11621, 11657, 11689, 11719, 11743, 11779,
  11813, 11839, 11867, 11903, 11939, 11971, 12007, 12043, 12073, 12109, 12143, 12163,
  12197, 12227, 12263, 12301, 12329, 12347, 12379, 12413, 12451, 12487, 12517, 12553,
  12589, 12619, 12653, 12689, 12721, 12757, 12791, 12829, 12853, 12893, 12923, 12959,
  12983, 13009, 13049, 13063, 13103, 13127, 13163, 13187, 13219, 13259, 13297, 13339,
  13381, 13421, 13463, 13499, 13537, 13577, 13619, 13649, 13691, 13729, 13763, 13799,
  13841, 13883, 13921, 13963, 13999, 14033, 14071, 14107, 14149, 14177, 14221, 14251,
  14293, 14327, 14369, 14411, 14449, 14489, 14533, 14563, 14593, 14639, 14683, 14723
]
private lemma cert_chunk5 : checkChunk 11383 chunk5 14723 = true := by
  decide +kernel
private def chunk6 : List ℕ :=
[
  14767, 14813, 14851, 14897, 14939, 14983, 15017, 15061, 15107, 15149, 15193, 15233,
  15277, 15319, 15361, 15401, 15443, 15473, 15511, 15559, 15607, 15649, 15683, 15731,
  15773, 15817, 15859, 15907, 15937, 15973, 16007, 16057, 16103, 16141, 16189, 16231,
  16273, 16319, 16369, 16417, 16453, 16493, 16529, 16573, 16619, 16661, 16703, 16747,
  16787, 16831, 16883, 16931, 16981, 17033, 17077, 17123, 17167, 17209, 17257, 17299,
  17351, 17401, 17449, 17497, 17551, 17599, 17627, 17681, 17729, 17783, 17837, 17891,
  17939, 17989, 18043, 18097, 18149, 18199, 18253, 18307, 18353, 18401, 18457, 18503,
  18553, 18593, 18637, 18691, 18749, 18803, 18859, 18917, 18973, 19031, 19087, 19141
]
private lemma cert_chunk6 : checkChunk 14723 chunk6 19141 = true := by
  decide +kernel
private def chunk7 : List ℕ :=
[
  19183, 19237, 19289, 19333, 19391, 19447, 19507, 19559, 19609, 19661, 19717, 19777,
  19819, 19867, 19927, 19979, 20029, 20089, 20149, 20201, 20261, 20323, 20369, 20431,
  20483, 20543, 20599, 20663, 20719, 20773, 20809, 20873, 20929, 20983, 21031, 21089,
  21149, 21211, 21277, 21341, 21407, 21467, 21529, 21589, 21649, 21713, 21773, 21841,
  21893, 21961, 22027, 22093, 22159, 22193, 22259, 22307, 22369, 22433, 22501, 22571,
  22639, 22709, 22777, 22817, 22877, 22943, 23011, 23081, 23143, 23209, 23279, 23339,
  23399, 23459, 23531, 23603, 23671, 23743, 23813, 23887, 23957, 24029, 24103, 24169,
  24239, 24281, 24337, 24413, 24481, 24551, 24623, 24697, 24767, 24841, 24917, 24989
]
private lemma cert_chunk7 : checkChunk 19141 chunk7 24989 = true := by
  decide +kernel
private def chunk8 : List ℕ :=
[
  25057, 25127, 25189, 25261, 25339, 25411, 25471, 25541, 25609, 25679, 25759, 25819,
  25889, 25969, 26041, 26119, 26189, 26267, 26347, 26423, 26501, 26573, 26647, 26729,
  26801, 26881, 26959, 27043, 27127, 27211, 27283, 27367, 27449, 27529, 27611, 27697,
  27779, 27851, 27919, 28001, 28087, 28163, 28229, 28309, 28393, 28477, 28559, 28643,
  28729, 28817, 28901, 28979, 29063, 29153, 29243, 29333, 29423, 29501, 29587, 29671,
  29761, 29851, 29927, 30013, 30103, 30187, 30271, 30347, 30431, 30517, 30593, 30677,
  30763, 30853, 30949, 31039, 31123, 31219, 31307, 31397, 31489, 31583, 31667, 31751,
  31849, 31907, 32003, 32099, 32191, 32261, 32359, 32443
]
private lemma cert_chunk8 : checkChunk 24989 chunk8 32400 = true := by
  decide +kernel

private lemma erdos_677_k_29_to_99 (m n k : ℕ)
    (hk29 : 29 ≤ k) (hk100 : k < 100) (hm_lt : m < 324 * k) (hm : n + k ≤ m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hm32400 : m < 32400 := by omega
  by_cases hm0 : m < 2269
  · exact checkChunk_sound chunk0 2 2269 cert_chunk0
      m n k hk29 hm_lt hm (by omega) hm0 hsmooth
  ·
    by_cases hm1 : m < 4507
    · exact checkChunk_sound chunk1 2269 4507 cert_chunk1
        m n k hk29 hm_lt hm (by omega) hm1 hsmooth
    ·
      by_cases hm2 : m < 6709
      · exact checkChunk_sound chunk2 4507 6709 cert_chunk2
          m n k hk29 hm_lt hm (by omega) hm2 hsmooth
      ·
        by_cases hm3 : m < 8893
        · exact checkChunk_sound chunk3 6709 8893 cert_chunk3
            m n k hk29 hm_lt hm (by omega) hm3 hsmooth
        ·
          by_cases hm4 : m < 11383
          · exact checkChunk_sound chunk4 8893 11383 cert_chunk4
              m n k hk29 hm_lt hm (by omega) hm4 hsmooth
          ·
            by_cases hm5 : m < 14723
            · exact checkChunk_sound chunk5 11383 14723 cert_chunk5
                m n k hk29 hm_lt hm (by omega) hm5 hsmooth
            ·
              by_cases hm6 : m < 19141
              · exact checkChunk_sound chunk6 14723 19141 cert_chunk6
                  m n k hk29 hm_lt hm (by omega) hm6 hsmooth
              ·
                by_cases hm7 : m < 24989
                · exact checkChunk_sound chunk7 19141 24989 cert_chunk7
                    m n k hk29 hm_lt hm (by omega) hm7 hsmooth
                ·
                  exact checkChunk_sound chunk8 24989 32400 cert_chunk8
                    m n k hk29 hm_lt hm (by omega) hm32400 hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1.H1
  try dsimp only
  intro m n k hk29 hk100 hm_lt hm hsmooth
  exact OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_Proof.erdos_677_k_29_to_99
    m n k hk29 hk100 hm_lt hm hsmooth
