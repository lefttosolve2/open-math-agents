import OMAReductions.R_oeis_a236074_R1

-- Step oeis-a236074.R1.H1: hypothesis H1 of reduction oeis-a236074.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a236074_R1_H1

open OMA.S_oeis_a236074

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => p * p > n || n % p != 0)

private lemma smallPrimes_cover : ∀ q < 38, q.Prime → q ∈ smallPrimes := by decide
private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private lemma isPrimeB_iff {n : ℕ} (hn : n < 38 * 38) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h2, hall⟩ := h
    by_contra hnp
    have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hqsq : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp; nlinarith
    have hqlt : n.minFac < 38 := by nlinarith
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

private def primes220 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373]

private lemma primes220_eq : primes220 = (List.range 1374).filter isPrimeB := by decide +kernel
private lemma primes220_len : primes220.length = 220 := by decide +kernel

private lemma count_prime_eq (x : ℕ) (hx : x ≤ 1374) :
    Nat.count Nat.Prime x = ((List.range x).filter isPrimeB).length := by
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Nat.count_succ, List.range_succ, List.filter_append, List.length_append, ih (by omega)]
    have hk : k < 38 * 38 := by omega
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

private lemma pr_eq (j : ℕ) (hj1 : 1 ≤ j) (hj220 : j ≤ 220) :
    pr j = primes220.getD (j - 1) 0 := by
  unfold pr
  have hi' : j - 1 < primes220.length := by rw [primes220_len]; omega
  set q := primes220.getD (j - 1) 0
  have hq_mem : q ∈ (List.range 1374).filter isPrimeB := by
    rw [← primes220_eq]; dsimp only [q]; rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
  simp only [List.mem_filter, List.mem_range] at hq_mem
  have hq_prime : q.Prime := (isPrimeB_iff (by omega)).mp hq_mem.2
  have hcnt : Nat.count Nat.Prime q = j - 1 := by
    rw [count_prime_eq q (by omega)]
    have h1 := filter_range_getD_count 1374 (j - 1) (by rw [← primes220_eq]; exact hi')
    simpa only [← primes220_eq] using h1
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

private def witnessK : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 19, 35, 11, 48, 46, 26, 52, 28, 27, 32, 17, 25, 25, 22, 13, 36, 17, 40, 52, 23, 33, 42, 21, 19, 52, 19, 11, 26, 56, 28, 44, 23, 72, 27, 17, 54, 46, 22, 44, 40, 15, 16, 3, 4, 38, 6, 1, 2, 13, 24, 7, 17, 9, 16, 3, 4, 21, 6, 54, 33, 32, 18, 32, 25, 11, 48, 32, 30, 34, 73, 40, 33, 5, 16, 38, 8, 48, 10, 48, 12, 15, 16, 11, 33, 59, 20, 159, 19, 50, 13, 7, 95, 9, 22, 44, 27, 7, 14, 9, 19, 50, 18, 26, 13, 28, 28, 5, 18, 83, 8, 152, 10, 36, 12, 61, 17, 26, 25, 28, 13, 48, 17, 3, 4, 59, 6, 1, 2, 15, 16, 32, 24, 26, 13, 28, 141, 32, 24, 34, 67, 83, 15, 16, 30, 34, 15, 16, 119, 28, 115, 20, 17, 41, 89, 24, 13, 30, 7, 48, 9, 5, 61, 42, 8, 14, 10, 32, 12, 18, 17, 22, 67, 5, 172, 40, 8, 60, 10, 36, 5, 79, 153, 8, 5, 10, 59, 8, 89, 10, 59, 12, 5, 24, 82, 8, 97, 10, 94, 12, 3, 4, 3, 4, 104, 6, 8, 16, 10, 16, 1, 2, 7, 20, 9, 24, 21, 24, 11, 14, 67, 26, 110, 18, 3, 4, 77, 6, 59, 22, 79, 36, 13, 71, 141, 73, 11, 31, 87, 95, 21, 57, 89, 23, 132, 26, 115, 22, 15, 16, 53, 67, 5, 20, 79, 8, 13, 10, 5, 12, 76, 8, 85, 10, 15, 12, 46, 47, 5, 20, 15, 8, 11, 10, 53, 12, 44, 43, 129, 24, 68, 49, 50, 22, 77, 30, 13, 47, 32, 69, 34, 111, 7, 13, 9, 16, 40, 41, 66, 14, 73, 21, 77, 11, 7, 19, 9, 37, 28, 19, 62, 14, 92, 27, 22, 18, 13, 27, 47, 15, 5, 25, 42, 7, 20, 9, 5, 12, 24, 8, 14, 10, 5, 12, 18, 8, 91, 10, 59, 12, 44, 21, 71, 3, 4, 29, 6, 1, 2, 10, 94, 12, 92, 20, 74, 51, 5, 24, 104, 8, 3, 4, 42, 6, 54, 13, 62, 75, 49, 24, 1, 2, 16, 9, 58, 30, 20, 19, 14, 39, 24, 57, 18, 59, 80, 27, 30, 31, 36, 37, 73, 51, 5, 29, 42, 8, 16, 10, 74, 12, 20, 7, 71, 9, 24, 37, 47, 35, 14, 11, 30, 31, 18, 55, 95, 63, 75, 45, 62, 47, 22, 57, 58, 29, 52, 31, 49, 63, 5, 88, 71, 8, 61, 10, 5, 7, 80, 8, 16, 10, 61, 12, 14, 19, 43, 19, 18, 33, 52, 33, 26, 17, 28, 19, 44, 65, 46, 29, 5, 17, 36, 8, 38, 10, 38, 5, 32, 7, 8, 9, 10, 35, 12, 13, 14, 39, 34, 35, 18, 45, 38, 21, 40, 11, 62, 13, 26, 3, 4, 25, 6, 1, 2, 13, 22, 45, 36, 33, 26, 13, 16, 21, 38, 7, 20, 9, 26, 21, 24, 15, 14, 17, 26, 98, 18, 23, 22, 5, 5, 7, 8, 8, 10, 10, 12, 12, 14, 1, 2, 19, 18, 15, 16, 21, 28, 17, 20, 15, 16, 19, 24, 37, 20, 57, 53, 27, 24, 7, 36, 9, 32, 23, 30, 19, 14, 7, 38, 3, 4, 39, 6, 27, 10, 45, 12, 45, 18, 5, 48, 7, 8, 9, 10, 3, 4, 13, 6, 5, 24, 31, 8, 29, 10, 21, 12, 27, 49, 52, 26, 11, 28, 56, 43, 3, 4, 17, 6, 57, 20, 41, 22, 43, 24, 27, 42, 15, 16, 49, 30, 39, 20, 7, 34, 9, 24, 45, 49, 23, 14, 43, 30, 23, 18, 25, 43, 31, 19, 29, 43, 23, 49, 7, 95, 9, 27, 3, 4, 96, 6, 33, 46, 3, 4, 102, 6, 38, 17, 66, 41, 19, 43, 75, 46, 15, 16, 25, 49, 27, 20, 128, 23, 3, 4, 33, 6, 47, 53, 7, 30, 9, 41, 53, 61, 5, 14, 62, 8, 48, 10, 98, 12, 57, 24, 17, 47, 19, 62, 63, 30, 29, 13, 31, 13, 27, 37, 88, 37, 13, 21, 140, 21, 13, 57, 26, 38, 21, 40, 11, 19, 7, 26, 9, 11, 25, 26, 19, 14, 21, 11, 42, 18, 33, 26, 22, 27, 11, 42, 38, 44, 15, 16, 11, 36, 5, 20, 38, 8, 98, 10, 7, 12, 9, 15, 16, 30, 7, 14, 9, 16, 24, 18, 24, 14, 44, 40, 30, 7, 30, 9, 50, 41, 3, 4, 7, 6, 9, 10, 18, 12, 13, 13, 64, 57, 15, 16, 37, 51, 21, 20, 82, 5, 64, 24, 8, 28, 10, 31, 12, 30, 38, 31, 54, 36, 13, 37, 3, 4, 68, 6, 42, 3, 4, 3, 4, 29, 6, 26, 15, 16, 62, 1, 2, 20, 9, 57, 128, 24, 7, 14, 9, 34, 23, 18, 25, 14, 39, 31, 5, 18, 74, 8, 33, 10, 58, 12, 7, 39, 9, 39, 74, 54, 74, 14, 76, 15, 16, 18, 26, 50, 3, 4, 52, 6, 24, 9, 56, 58, 5, 37, 7, 8, 9, 10, 18, 12, 13, 14, 68, 61, 70, 18, 38, 25, 21, 29, 78, 29, 78, 7, 80, 9, 11, 23, 25]

private def checkOne (n : ℕ) : Bool :=
  let k := witnessK.getD n 0
  let pv := phiTab.getD k 0 + phiTab.getD (n - k) 0 / 6 + 1
  let pr2p := primes220.getD (2 * pv - 1) 0
  let prp := primes220.getD (pv - 1) 0
  let prh := primes220.getD ((pv - 1) / 2 - 1) 0
  0 < k && k < n && (phiTab.getD (n - k) 0 % 6 == 0) &&
    3 ≤ pv && 2 * pv ≤ 220 &&
    isPrimeB pv &&
    (pr2p - 2 * prp < 38 * 38) && isPrimeB (pr2p - 2 * prp) &&
    (prp - 2 * prh < 38 * 38) && isPrimeB (prp - 2 * prh)

private lemma checkAll : (List.range 884).all (fun i => checkOne (i + 117)) = true := by
  decide +kernel

private lemma set_finite (n : ℕ) : {t : ℕ | P n t}.Finite := by
  refine (Finset.range n).finite_toSet.subset ?_
  intro k hk
  simp only [Finset.mem_coe, Finset.mem_range]
  exact hk.2.1

theorem h1 : OMA.R_oeis_a236074_R1.H1 := by
  intro n hn116 hn1000
  have hck := List.all_eq_true.mp checkAll (n - 117) (List.mem_range.mpr (by omega))
  rw [show n - 117 + 117 = n by omega] at hck
  dsimp only [checkOne] at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hkn⟩, hmod⟩, hp3⟩, h2p⟩, hpB⟩, hv1lt⟩, hv1B⟩, hv2lt⟩, hv2B⟩ := hck
  set k := witnessK.getD n 0
  have hpk := phiTab_getD k (by omega)
  have hpnk := phiTab_getD (n - k) (by omega)
  have hpv_eq : phiTab.getD k 0 + phiTab.getD (n - k) 0 / 6 + 1 = p n k := by
    unfold p; rw [hpk, hpnk]
  rw [hpv_eq] at hp3 h2p hpB hv1lt hv1B hv2lt hv2B
  rw [hpnk] at hmod
  have hpr2p : pr (2 * p n k) = primes220.getD (2 * p n k - 1) 0 := pr_eq (2 * p n k) (by omega) h2p
  have hprp : pr (p n k) = primes220.getD (p n k - 1) 0 := pr_eq (p n k) (by omega) (by omega)
  have hprh : pr ((p n k - 1) / 2) = primes220.getD ((p n k - 1) / 2 - 1) 0 :=
    pr_eq ((p n k - 1) / 2) (by omega) (by omega)
  unfold a
  refine (Set.ncard_pos (set_finite n)).mpr ⟨k, hk0, hkn, Nat.dvd_of_mod_eq_zero hmod, ?_, ?_, ?_⟩
  · exact (isPrimeB_iff (by omega)).mp hpB
  · rw [hpr2p, hprp]; exact (isPrimeB_iff hv1lt).mp hv1B
  · rw [hprp, hprh]; exact (isPrimeB_iff hv2lt).mp hv2B

end OMA.P_oeis_a236074_R1_H1

theorem OMA.solution : OMA.R_oeis_a236074_R1.H1 :=
  OMA.P_oeis_a236074_R1_H1.h1
