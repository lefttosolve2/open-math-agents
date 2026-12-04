import OMAReductions.R_oeis_a235682_R1

-- Step oeis-a235682.R1.H1: hypothesis H1 of reduction oeis-a235682.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a235682_R1_H1

open OMA.S_oeis_a235682

private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

private def isTinyPrimeB (n : ℕ) : Bool :=
  2 ≤ n && tinyPrimes.all (fun p => p * p > n || n % p != 0)

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => p * p > n || n % p != 0)

private lemma tinyPrimes_prime : ∀ p ∈ tinyPrimes, p.Prime := by decide

private lemma isTinyPrimeB_of_prime {n : ℕ} (hn : n.Prime) : isTinyPrimeB n = true := by
  simp only [isTinyPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hn.two_le, fun p hp => ?_⟩
  by_cases hgt : p * p > n
  · exact Or.inl hgt
  · right; intro hmod
    have hp_prime := tinyPrimes_prime p hp
    rcases hn.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · exact hp_prime.ne_one h1
    · have hp2 := hp_prime.two_le; nlinarith

private lemma smallPrimes_cover_aux :
    (List.range 291).all (fun q => !isTinyPrimeB q || q ∈ smallPrimes) = true := by
  decide +kernel

private lemma smallPrimes_cover : ∀ q < 291, q.Prime → q ∈ smallPrimes := by
  intro q hqlt hqp
  have h := List.all_eq_true.mp smallPrimes_cover_aux q (List.mem_range.mpr hqlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with hfalse | hmem
  · have ht := isTinyPrimeB_of_prime hqp; rw [ht] at hfalse; exact Bool.noConfusion hfalse
  · exact hmem

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide +kernel

private lemma isPrimeB_iff {n : ℕ} (hn : n < 291 * 291) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h2, hall⟩ := h
    by_contra hnp
    have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hqsq : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp; nlinarith
    have hqlt : n.minFac < 291 := by nlinarith
    rcases hall n.minFac (smallPrimes_cover n.minFac hqlt hq) with hgt | hndvd
    · omega
    · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hn_p
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hn_p.two_le, fun p hp => ?_⟩
    by_cases hgt : p * p > n
    · exact Or.inl hgt
    · right; intro hmod
      have hp_prime := smallPrimes_prime p hp
      rcases hn_p.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
      · exact hp_prime.ne_one h1
      · have hp2 := hp_prime.two_le; nlinarith

private def primes295 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933]
private lemma primes295_eq : primes295 = (List.range 1934).filter isPrimeB := by decide +kernel
private lemma primes295_len : primes295.length = 295 := by decide +kernel

private lemma count_prime_eq (x : ℕ) (hx : x ≤ 1934) :
    Nat.count Nat.Prime x = ((List.range x).filter isPrimeB).length := by
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Nat.count_succ, List.range_succ, List.filter_append, List.length_append, ih (by omega)]
    have hk : k < 291 * 291 := by omega
    by_cases hp : k.Prime
    · have hb : isPrimeB k = true := (isPrimeB_iff hk).mpr hp; simp [hp, hb]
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
      · rw [List.getD_append _ _ _ _ hlt]; exact ih i hlt
      · have heq : i = ((List.range k).filter isPrimeB).length := by simp at hi; omega
        subst heq; rw [List.getD_append_right _ _ _ _ le_rfl]; simp
    · simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil] at hi ⊢
      exact ih i hi

private lemma pr_eq (j : ℕ) (hj1 : 1 ≤ j) (hj295 : j ≤ 295) :
    pr j = primes295.getD (j - 1) 0 := by
  unfold pr
  have hi' : j - 1 < primes295.length := by rw [primes295_len]; omega
  set q := primes295.getD (j - 1) 0
  have hq_mem : q ∈ (List.range 1934).filter isPrimeB := by
    rw [← primes295_eq]; dsimp only [q]; rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
  simp only [List.mem_filter, List.mem_range] at hq_mem
  have hq_prime : q.Prime := (isPrimeB_iff (by omega)).mp hq_mem.2
  have hcnt : Nat.count Nat.Prime q = j - 1 := by
    rw [count_prime_eq q (by omega)]
    have h1 := filter_range_getD_count 1934 (j - 1) (by rw [← primes295_eq]; exact hi')
    simpa only [← primes295_eq] using h1
  rw [← hcnt]
  exact Nat.nth_count hq_prime

private def phiPrimes32 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma phiPrimes32_prime : ∀ p ∈ phiPrimes32, p.Prime := by decide
private lemma phiPrimes32_cover : ∀ q < 32, q.Prime → q ∈ phiPrimes32 := by decide

private def stripPowFuel : ℕ → ℕ → ℕ → (ℕ × ℕ)
  | 0, _, n => (1, n)
  | fuel + 1, p, n =>
    if n % p == 0 then
      let res := stripPowFuel fuel p (n / p)
      (p * res.1, res.2)
    else (1, n)

private lemma stripPowFuel_spec : ∀ (fuel p n : ℕ), 2 ≤ p → 0 < n → n < 2 ^ fuel →
    let res := stripPowFuel fuel p n
    res.1 * res.2 = n ∧ ¬ p ∣ res.2 ∧ 0 < res.2 ∧ ∃ e, res.1 = p ^ e
  | 0, _, n, _, hn0, hlt => by simp at hlt; omega
  | fuel + 1, p, n, hp2, hn0, hlt => by
    dsimp only [stripPowFuel]
    by_cases hdiv : n % p = 0
    · rw [if_pos (by simp [hdiv])]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hdiv
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn0 hdvd) (by omega)
      have hdiv_lt : n / p < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        have hle : n / p ≤ n / 2 := Nat.div_le_div_left hp2 (by decide)
        omega
      have ih := stripPowFuel_spec fuel p (n / p) hp2 hdiv_pos hdiv_lt
      obtain ⟨hmul, hndvd, hpos, e, he⟩ := ih
      refine ⟨?_, hndvd, hpos, e + 1, ?_⟩
      · calc p * (stripPowFuel fuel p (n / p)).1 * (stripPowFuel fuel p (n / p)).2
            = p * ((stripPowFuel fuel p (n / p)).1 * (stripPowFuel fuel p (n / p)).2) := by ring
          _ = p * (n / p) := by rw [hmul]
          _ = n := Nat.mul_div_cancel' hdvd
      · rw [he, pow_succ']
    · rw [if_neg (by simp [hdiv])]
      exact ⟨one_mul n, fun hd => hdiv (Nat.mod_eq_zero_of_dvd hd), hn0, 0, rfl⟩

private def phiFromPrimes : List ℕ → ℕ → ℕ
  | [], n => if n ≤ 1 then 1 else n - 1
  | p :: ps, n =>
    if n % p == 0 then
      let res := stripPowFuel 10 p (n / p)
      (p - 1) * res.1 * phiFromPrimes ps res.2
    else phiFromPrimes ps n

private lemma phiFromPrimes_eq : ∀ (ps : List ℕ) (n : ℕ),
    (∀ p ∈ ps, p.Prime) → 0 < n → n < 32 * 32 →
    (∀ q < 32, q.Prime → q ∣ n → q ∈ ps) →
    phiFromPrimes ps n = Nat.totient n
  | [], n, _, hn0, hnlt, hcov => by
    dsimp only [phiFromPrimes]
    by_cases h1 : n ≤ 1
    · rw [if_pos h1]
      have : n = 1 := by omega
      subst this; simp
    · rw [if_neg h1]
      have hpr : n.Prime := by
        by_contra hnp
        have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hqsq : n.minFac * n.minFac ≤ n := by
          have := Nat.minFac_sq_le_self hn0 hnp; nlinarith
        have hqlt : n.minFac < 32 := by nlinarith
        exact List.not_mem_nil (hcov n.minFac hqlt hq (Nat.minFac_dvd n))
      exact (Nat.totient_prime hpr).symm
  | p :: ps, n, hps, hn0, hnlt, hcov => by
    have hp : p.Prime := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem p hq)
    dsimp only [phiFromPrimes]
    by_cases hdiv : n % p = 0
    · rw [if_pos (by simp [hdiv])]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hdiv
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn0 hdvd) hp.pos
      have hdiv_lt : n / p < 2 ^ 10 := by
        have := Nat.div_le_self n p; omega
      obtain ⟨hmul, hndvd, hrem_pos, e, he⟩ :=
        stripPowFuel_spec 10 p (n / p) hp.two_le hdiv_pos hdiv_lt
      set res := stripPowFuel 10 p (n / p)
      have hneq : p ^ (e + 1) * res.2 = n := by
        calc p ^ (e + 1) * res.2 = p * (p ^ e * res.2) := by rw [pow_succ']; ring
          _ = p * (res.1 * res.2) := by rw [← he]
          _ = p * (n / p) := by rw [hmul]
          _ = n := Nat.mul_div_cancel' hdvd
      have hrem_le : res.2 ≤ n := by
        have h1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
        nlinarith
      have hrem_cov : ∀ q < 32, q.Prime → q ∣ res.2 → q ∈ ps := by
        intro q hq32 hqp hqrem
        have hqn : q ∣ n := hqrem.trans ⟨p ^ (e + 1), by rw [mul_comm, hneq]⟩
        rcases List.mem_cons.mp (hcov q hq32 hqp hqn) with rfl | hmem
        · exact absurd hqrem hndvd
        · exact hmem
      have ih := phiFromPrimes_eq ps res.2 hps' hrem_pos (by omega) hrem_cov
      have hcop : Nat.Coprime (p ^ (e + 1)) res.2 :=
        (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (e + 1)
      rw [ih, ← hneq, Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp e, he]
      ring
    · rw [if_neg (by simp [hdiv])]
      apply phiFromPrimes_eq ps n hps' hn0 hnlt
      intro q hq32 hqp hqn
      rcases List.mem_cons.mp (hcov q hq32 hqp hqn) with rfl | hmem
      · exact absurd (Nat.mod_eq_zero_of_dvd hqn) hdiv
      · exact hmem

private def phiB (n : ℕ) : ℕ :=
  if n == 0 then 0 else phiFromPrimes phiPrimes32 n

private lemma phiB_eq_totient (n : ℕ) (hn : n ≤ 1000) : phiB n = Nat.totient n := by
  unfold phiB
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have hne : (n == 0) = false := beq_false_of_ne (by omega)
    rw [hne, if_neg (by decide)]
    exact phiFromPrimes_eq phiPrimes32 n phiPrimes32_prime hpos (by omega)
      (fun q hq32 hqp _ => phiPrimes32_cover q hq32 hqp)

private def phiTab : List ℕ := [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30, 16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42, 20, 32, 24, 52, 18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24, 70, 24, 72, 36, 40, 36, 60, 24, 78, 32, 54, 40, 82, 24, 64, 42, 56, 40, 88, 24, 72, 44, 60, 46, 72, 32, 96, 42, 60, 40, 100, 32, 102, 48, 48, 52, 106, 36, 108, 40, 72, 48, 112, 36, 88, 56, 72, 58, 96, 32, 110, 60, 80, 60, 100, 36, 126, 64, 84, 48, 130, 40, 108, 66, 72, 64, 136, 44, 138, 48, 92, 70, 120, 48, 112, 72, 84, 72, 148, 40, 150, 72, 96, 60, 120, 48, 156, 78, 104, 64, 132, 54, 162, 80, 80, 82, 166, 48, 156, 64, 108, 84, 172, 56, 120, 80, 116, 88, 178, 48, 180, 72, 120, 88, 144, 60, 160, 92, 108, 72, 190, 64, 192, 96, 96, 84, 196, 60, 198, 80, 132, 100, 168, 64, 160, 102, 132, 96, 180, 48, 210, 104, 140, 106, 168, 72, 180, 108, 144, 80, 192, 72, 222, 96, 120, 112, 226, 72, 228, 88, 120, 112, 232, 72, 184, 116, 156, 96, 238, 64, 240, 110, 162, 120, 168, 80, 216, 120, 164, 100, 250, 72, 220, 126, 128, 128, 256, 84, 216, 96, 168, 130, 262, 80, 208, 108, 176, 132, 268, 72, 270, 128, 144, 136, 200, 88, 276, 138, 180, 96, 280, 92, 282, 140, 144, 120, 240, 96, 272, 112, 192, 144, 292, 84, 232, 144, 180, 148, 264, 80, 252, 150, 200, 144, 240, 96, 306, 120, 204, 120, 310, 96, 312, 156, 144, 156, 316, 104, 280, 128, 212, 132, 288, 108, 240, 162, 216, 160, 276, 80, 330, 164, 216, 166, 264, 96, 336, 156, 224, 128, 300, 108, 294, 168, 176, 172, 346, 112, 348, 120, 216, 160, 352, 116, 280, 176, 192, 178, 358, 96, 342, 180, 220, 144, 288, 120, 366, 176, 240, 144, 312, 120, 372, 160, 200, 184, 336, 108, 378, 144, 252, 190, 382, 128, 240, 192, 252, 192, 388, 96, 352, 168, 260, 196, 312, 120, 396, 198, 216, 160, 400, 132, 360, 200, 216, 168, 360, 128, 408, 160, 272, 204, 348, 132, 328, 192, 276, 180, 418, 96, 420, 210, 276, 208, 320, 140, 360, 212, 240, 168, 430, 144, 432, 180, 224, 216, 396, 144, 438, 160, 252, 192, 442, 144, 352, 222, 296, 192, 448, 120, 400, 224, 300, 226, 288, 144, 456, 228, 288, 176, 460, 120, 462, 224, 240, 232, 466, 144, 396, 184, 312, 232, 420, 156, 360, 192, 312, 238, 478, 128, 432, 240, 264, 220, 384, 162, 486, 240, 324, 168, 490, 160, 448, 216, 240, 240, 420, 164, 498, 200, 332, 250, 502, 144, 400, 220, 312, 252, 508, 128, 432, 256, 324, 256, 408, 168, 460, 216, 344, 192, 520, 168, 522, 260, 240, 262, 480, 160, 506, 208, 348, 216, 480, 176, 424, 264, 356, 268, 420, 144, 540, 270, 360, 256, 432, 144, 546, 272, 360, 200, 504, 176, 468, 276, 288, 276, 556, 180, 504, 192, 320, 280, 562, 184, 448, 282, 324, 280, 568, 144, 570, 240, 380, 240, 440, 192, 576, 272, 384, 224, 492, 192, 520, 288, 288, 292, 586, 168, 540, 232, 392, 288, 592, 180, 384, 296, 396, 264, 598, 160, 600, 252, 396, 300, 440, 200, 606, 288, 336, 240, 552, 192, 612, 306, 320, 240, 616, 204, 618, 240, 396, 310, 528, 192, 500, 312, 360, 312, 576, 144, 630, 312, 420, 316, 504, 208, 504, 280, 420, 256, 640, 212, 642, 264, 336, 288, 646, 216, 580, 240, 360, 324, 652, 216, 520, 320, 432, 276, 658, 160, 660, 330, 384, 328, 432, 216, 616, 332, 444, 264, 600, 192, 672, 336, 360, 312, 676, 224, 576, 256, 452, 300, 682, 216, 544, 294, 456, 336, 624, 176, 690, 344, 360, 346, 552, 224, 640, 348, 464, 240, 700, 216, 648, 320, 368, 352, 600, 232, 708, 280, 468, 352, 660, 192, 480, 356, 476, 358, 718, 192, 612, 342, 480, 360, 560, 220, 726, 288, 486, 288, 672, 240, 732, 366, 336, 352, 660, 240, 738, 288, 432, 312, 742, 240, 592, 372, 492, 320, 636, 200, 750, 368, 500, 336, 600, 216, 756, 378, 440, 288, 760, 252, 648, 380, 384, 382, 696, 256, 768, 240, 512, 384, 772, 252, 600, 384, 432, 388, 720, 192, 700, 352, 504, 336, 624, 260, 786, 392, 524, 312, 672, 240, 720, 396, 416, 396, 796, 216, 736, 320, 528, 400, 720, 264, 528, 360, 536, 400, 808, 216, 810, 336, 540, 360, 648, 256, 756, 408, 432, 320, 820, 272, 822, 408, 400, 348, 826, 264, 828, 328, 552, 384, 672, 276, 664, 360, 540, 418, 838, 192, 812, 420, 560, 420, 624, 276, 660, 416, 564, 320, 792, 280, 852, 360, 432, 424, 856, 240, 858, 336, 480, 430, 862, 288, 688, 432, 544, 360, 780, 224, 792, 432, 576, 396, 600, 288, 876, 438, 584, 320, 880, 252, 882, 384, 464, 442, 886, 288, 756, 352, 540, 444, 828, 296, 712, 384, 528, 448, 840, 240, 832, 400, 504, 448, 720, 300, 906, 452, 600, 288, 910, 288, 820, 456, 480, 456, 780, 288, 918, 352, 612, 460, 840, 240, 720, 462, 612, 448, 928, 240, 756, 464, 620, 466, 640, 288, 936, 396, 624, 368, 940, 312, 880, 464, 432, 420, 946, 312, 864, 360, 632, 384, 952, 312, 760, 476, 560, 478, 816, 256, 930, 432, 636, 480, 768, 264, 966, 440, 576, 384, 970, 324, 828, 486, 480, 480, 976, 324, 880, 336, 648, 490, 982, 320, 784, 448, 552, 432, 924, 240, 990, 480, 660, 420, 792, 328, 996, 498, 648, 400]
private lemma phiTab_eq : (List.range 1001).all (fun n => phiTab.getD n 0 == phiB n) = true := by
  decide +kernel

private lemma phiTab_getD (n : ℕ) (hn : n ≤ 1000) : phiTab.getD n 0 = Nat.totient n := by
  have h := List.all_eq_true.mp phiTab_eq n (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at h
  rw [h, phiB_eq_totient n hn]

private def witnessK : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 23, 57, 11, 74, 39, 50, 76, 58, 74, 62, 5, 23, 64, 8, 5, 10, 68, 8, 11, 10, 62, 12, 21, 24, 11, 19, 62, 25, 58, 22, 5, 43, 5, 8, 46, 10, 5, 12, 56, 8, 44, 10, 58, 12, 38, 23, 44, 11, 70, 11, 32, 21, 34, 34, 5, 39, 26, 8, 16, 10, 22, 12, 20, 23, 50, 5, 16, 5, 8, 35, 8, 5, 10, 1, 2, 17, 10, 48, 12, 11, 30, 37, 72, 43, 40, 69, 32, 17, 34, 15, 16, 37, 34, 20, 20, 4, 50, 33, 24, 15, 16, 5, 32, 18, 8, 19, 10, 37, 12, 5, 40, 11, 8, 27, 10, 17, 12, 14, 48, 37, 76, 15, 16, 11, 36, 10, 20, 11, 34, 19, 24, 31, 34, 15, 16, 5, 30, 27, 8, 7, 10, 5, 12, 21, 8, 5, 10, 5, 12, 45, 8, 5, 10, 5, 12, 46, 8, 63, 10, 21, 12, 17, 62, 210, 40, 13, 28, 33, 72, 15, 16, 5, 48, 21, 8, 11, 10, 35, 12, 9, 28, 39, 52, 29, 30, 25, 22, 7, 36, 5, 102, 19, 8, 33, 10, 21, 12, 17, 18, 27, 26, 35, 28, 25, 44, 39, 70, 13, 72, 5, 36, 33, 8, 25, 10, 13, 12, 23, 52, 35, 26, 33, 28, 21, 34, 23, 54, 19, 26, 45, 28, 35, 84, 13, 82, 27, 42, 29, 36, 13, 56, 21, 32, 9, 42, 7, 26, 9, 16, 23, 60, 19, 14, 7, 28, 17, 18, 15, 44, 27, 14, 7, 30, 7, 50, 9, 46, 5, 42, 25, 8, 3, 4, 17, 6, 11, 26, 33, 28, 45, 66, 13, 16, 105, 80, 335, 36, 13, 44, 21, 34, 11, 42, 29, 50, 21, 28, 11, 60, 7, 26, 9, 28, 15, 36, 7, 14, 9, 22, 17, 18, 5, 14, 51, 8, 29, 42, 13, 12, 105, 46, 5, 58, 239, 8, 21, 10, 23, 12, 7, 26, 9, 28, 5, 20, 289, 8, 39, 10, 15, 36, 241, 48, 45, 20, 41, 42, 13, 24, 5, 46, 23, 60, 241, 10, 21, 12, 23, 96, 19, 26, 39, 28, 17, 102, 287, 287, 27, 58, 15, 36, 227, 205, 211, 20, 11, 42, 387, 24, 75, 46, 257, 84, 305, 30, 233, 22, 11, 90, 55, 32, 259, 34, 29, 48, 305, 61, 223, 22, 11, 48, 7, 32, 9, 34, 29, 48, 369, 14, 5, 22, 211, 18, 287, 10, 387, 12, 199, 48, 7, 49, 9, 16, 193, 150, 223, 14, 247, 81, 35, 18, 7, 85, 9, 58, 5, 30, 229, 14, 45, 10, 5, 18, 223, 8, 193, 10, 239, 12, 221, 32, 221, 34, 385, 150, 32, 73, 15, 16, 35, 121, 229, 20, 39, 70, 333, 24, 429, 117, 45, 495, 17, 30, 221, 91, 100, 52, 17, 60, 191, 56, 173, 163, 60, 90, 110, 32, 224, 34, 154, 71, 211, 32, 182, 34, 235, 72, 146, 161, 148, 40, 17, 48, 38, 37, 167, 75, 5, 48, 62, 8, 38, 10, 82, 12, 191, 32, 494, 34, 22, 60, 186, 155, 260, 40, 150, 47, 54, 478, 15, 16, 100, 48, 122, 20, 124, 109, 386, 24, 228, 45, 74, 97, 76, 30, 191, 9, 52, 502, 217, 183, 14, 99, 151, 446, 18, 243, 158, 101, 476, 133, 17, 243, 132, 25, 70, 464, 72, 19, 199, 19, 163, 33, 78, 159, 108, 32, 124, 34, 84, 11, 114, 482, 44, 40, 90, 285, 38, 79, 15, 16, 22, 48, 126, 20, 163, 121, 186, 24, 216, 484, 302, 91, 54, 30, 54, 95, 131, 61, 163, 123, 167, 95, 131, 61, 248, 189, 199, 388, 327, 446, 162, 111, 254, 77, 127, 91, 212, 111, 161, 77, 161, 478, 127, 117, 252, 376, 151, 362, 151, 93, 219, 574, 303, 43, 218, 93, 292, 65, 127, 49, 139, 81, 181, 346, 399, 79, 146, 620, 148, 31, 113, 37, 146, 69, 148, 446, 158, 31, 122, 135, 124, 334, 155, 332, 109, 326, 124, 448, 291, 49, 146, 51, 131, 572, 107, 314, 86, 63, 181, 101, 62, 25, 145, 362, 64, 35, 139, 302, 62, 33, 76, 422, 405, 302, 103, 45, 154, 422, 97, 338, 44, 302, 52, 292, 151, 19, 50, 15, 16, 446, 187, 7, 20, 3, 4, 7, 6, 9, 14, 470, 70, 406, 14, 326, 38, 81, 18, 262, 78, 412, 159, 358, 163, 262, 84, 804, 215, 328, 231, 352, 54, 103, 254, 804, 131, 398, 222, 79, 816, 254, 163, 244, 180, 774, 79, 248, 600, 398, 79, 532, 103, 81, 201, 226, 624, 254, 245, 334, 163, 232, 73, 434, 73, 218, 570, 364, 71, 302, 129, 278, 720, 214, 71, 206, 122, 774, 151, 400, 67, 618, 91, 380, 95, 286, 67, 31, 147, 206, 151, 71, 243, 242, 145, 81, 160, 398, 61, 7, 61, 9, 111, 448, 243, 382, 14, 302, 117, 310, 18, 410, 315, 172, 77, 362, 77, 19, 62, 290, 113, 244, 243, 164, 135, 27, 135, 474, 546, 158, 93, 81, 93, 398, 162, 146, 38, 146, 99, 142, 47, 31, 73, 152, 780, 142, 47, 134, 81, 350, 101, 362, 43, 134, 43, 206, 163, 344, 41, 122, 49, 122, 139, 124, 95, 334, 121, 262, 71, 118, 47, 182, 55, 182, 153, 322, 162, 254, 131, 190, 111, 190, 546, 672, 960, 158, 117, 94, 219, 254, 31, 104, 75, 94, 213, 86]

private def checkOne (n : ℕ) : Bool :=
  let k := witnessK.getD n 0
  let m := n - k
  let pv := phiTab.getD k 0 + phiTab.getD m 0 / 2 + 1
  let prp := primes295.getD (pv - 1) 0
  0 < k && 2 < m && k + m == n &&
    1 ≤ pv && pv ≤ 295 && isPrimeB pv &&
    (prp - pv + 1 < 291 * 291) && isPrimeB (prp - pv + 1) &&
    (pv * (pv + 1) - prp < 291 * 291) && isPrimeB (pv * (pv + 1) - prp)

private lemma checkAll : (List.range 916).all (fun i => checkOne (i + 85)) = true := by
  decide +kernel

private lemma set_finite (n : ℕ) : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  refine ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).finite_toSet).subset ?_
  rintro ⟨k, m⟩ h
  simp only [Set.mem_setOf_eq, P] at h
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega⟩

theorem h1 : OMA.R_oeis_a235682_R1.H1 := by
  intro n hn84 hn1000
  have hck := List.all_eq_true.mp checkAll (n - 85) (List.mem_range.mpr (by omega))
  rw [show n - 85 + 85 = n by omega] at hck
  dsimp only [checkOne] at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hm2⟩, hkm⟩, hp1⟩, hp295⟩, hpB⟩, hv1lt⟩, hv1B⟩, hv2lt⟩, hv2B⟩ := hck
  set k := witnessK.getD n 0
  set m := n - k
  have hpk := phiTab_getD k (by omega)
  have hpm := phiTab_getD m (by omega)
  have hpv_eq : phiTab.getD k 0 + phiTab.getD m 0 / 2 + 1 = p k m := by
    unfold p; rw [hpk, hpm]
  rw [hpv_eq] at hp1 hp295 hpB hv1lt hv1B hv2lt hv2B
  have hprp : pr (p k m) = primes295.getD (p k m - 1) 0 := pr_eq (p k m) hp1 hp295
  unfold a
  refine (Set.ncard_pos (set_finite n)).mpr ⟨(k, m), hkm, hk0, hm2, ?_, ?_, ?_⟩
  · change (p k m).Prime; exact (isPrimeB_iff (by omega)).mp hpB
  · rw [hprp]; exact (isPrimeB_iff hv1lt).mp hv1B
  · rw [hprp]; exact (isPrimeB_iff hv2lt).mp hv2B

end OMA.P_oeis_a235682_R1_H1

theorem OMA.solution : OMA.R_oeis_a235682_R1.H1 :=
  OMA.P_oeis_a235682_R1_H1.h1
