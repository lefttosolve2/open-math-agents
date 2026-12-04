import OMAReductions.R_oeis_a236358_R1

-- Step oeis-a236358.R1.H1: hypothesis H1 of reduction oeis-a236358.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a236358_R1_H1

open OMA.S_oeis_a236358

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * a) % m else sq

private lemma powModFuel_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powModFuel fuel a e m = a ^ e % m
  | 0, a, e, m, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powModFuel]
  | fuel + 1, a, e, m, he => by
    unfold powModFuel
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · simp
    · have hne : (e == 0) = false := beq_false_of_ne (by omega)
      rw [hne, if_neg (by decide)]
      have hdiv : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      dsimp only
      rw [powModFuel_eq fuel a (e / 2) m hdiv]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · rw [if_pos (by simp [hodd]), Nat.mod_mul_mod, ← pow_succ]; congr 2; omega
      · rw [if_neg (by simp [hodd])]; congr 2; omega

private def powMod (a e m : ℕ) : ℕ := powModFuel 100 a e m

private lemma proth_prime (m a : ℕ) (hm : 1 ≤ m) (hm60 : m ≤ 60)
    (h1 : powMod a (2 * 3 ^ m) (2 * 3 ^ m + 1) = 1)
    (h2 : powMod a (3 ^ m) (2 * 3 ^ m + 1) ≠ 1)
    (h3 : powMod a (2 * 3 ^ (m - 1)) (2 * 3 ^ m + 1) ≠ 1) :
    (2 * 3 ^ m + 1).Prime := by
  set p := 2 * 3 ^ m + 1
  have hp1 : 1 < p := by have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide); omega
  have hcast : ∀ e < 2 ^ 100, ((a : ZMod p) ^ e = 1) ↔ powMod a e p = 1 := by
    intro e he
    rw [powMod, powModFuel_eq 100 a e p he, ← Nat.cast_pow]
    constructor
    · intro hz
      have h0 : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hz
      have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).mp h0
      rwa [Nat.mod_eq_of_lt hp1] at hmod
    · intro hmod
      have hmod' : a ^ e % p = 1 % p := by rwa [Nat.mod_eq_of_lt hp1]
      have hz := (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).mpr hmod'
      simpa using hz
  apply lucas_primality p (a : ZMod p)
  · have hlt100 : 2 * 3 ^ m < 2 ^ 100 := by
      have : 3 ^ m ≤ 3 ^ 60 := Nat.pow_le_pow_right (by decide) hm60
      have : 2 * 3 ^ 60 < 2 ^ 100 := by decide
      omega
    rw [show p - 1 = 2 * 3 ^ m by omega, hcast _ hlt100]
    exact h1
  · intro q hq hdvd
    rw [show p - 1 = 2 * 3 ^ m by omega] at hdvd ⊢
    rcases hq.dvd_mul.mp hdvd with hq2 | hq3
    · have hqeq : q = 2 := (Nat.prime_two.eq_one_or_self_of_dvd q hq2).resolve_left hq.ne_one
      subst hqeq
      have hlt100 : 3 ^ m < 2 ^ 100 := by
        have : 3 ^ m ≤ 3 ^ 60 := Nat.pow_le_pow_right (by decide) hm60
        have : 3 ^ 60 < 2 ^ 100 := by decide
        omega
      rw [Nat.mul_div_cancel_left (3 ^ m) (by decide : 0 < 2), ne_eq, hcast _ hlt100]
      exact h2
    · have hq3' : q ∣ 3 := hq.dvd_of_dvd_pow hq3
      have hqeq : q = 3 := ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd q hq3').resolve_left hq.ne_one
      subst hqeq
      have hdiv : 2 * 3 ^ m / 3 = 2 * 3 ^ (m - 1) := by
        have hpow : 3 ^ m = 3 ^ (m - 1) * 3 := by
          rw [← pow_succ, Nat.sub_add_cancel hm]
        rw [hpow, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 3)]
      have hlt100 : 2 * 3 ^ (m - 1) < 2 ^ 100 := by
        have : 3 ^ (m - 1) ≤ 3 ^ 60 := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 * 3 ^ 60 < 2 ^ 100 := by decide
        omega
      rw [hdiv, ne_eq, hcast _ hlt100]
      exact h3

private def goodCerts : List (ℕ × ℕ) := [(2, 2), (4, 2), (5, 3), (6, 3), (9, 3), (16, 2), (17, 5), (30, 3), (54, 3), (57, 3), (60, 3)]

private lemma certs_ok :
    goodCerts.all (fun ma =>
      let m := ma.1; let a := ma.2; let p := 2 * 3 ^ m + 1
      1 ≤ m && m ≤ 60 && powMod a (2 * 3 ^ m) p == 1 &&
        powMod a (3 ^ m) p != 1 && powMod a (2 * 3 ^ (m - 1)) p != 1) = true := by
  decide +kernel

private def goodMs : List ℕ := [2, 4, 5, 6, 9, 16, 17, 30, 54, 57, 60]

private lemma goodM_prime (m : ℕ) (hm : m ∈ goodMs) : (2 * 3 ^ m + 1).Prime := by
  have hmem : ∃ a, (m, a) ∈ goodCerts := by
    simp only [goodMs, goodCerts, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨a, ha⟩ := hmem
  have hck := List.all_eq_true.mp certs_ok (m, a) ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hck
  exact proth_prime m a hck.1.1.1.1 hck.1.1.1.2 hck.1.1.2 hck.1.2 hck.2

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

private def witnessK : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 2, 4, 3, 4, 7, 6, 7, 15, 9, 17, 1, 2, 4, 5, 6, 1, 2, 4, 8, 6, 7, 1, 2, 7, 8, 9, 1, 2, 5, 16, 7, 3, 4, 5, 6, 3, 4, 3, 4, 1, 2, 5, 6, 9, 8, 18, 5, 11, 3, 4, 3, 3, 4, 1, 2, 8, 7, 8, 1, 2, 5, 12, 7, 8, 9, 10, 5, 3, 4, 7, 1, 2, 4, 3, 4, 1, 2, 16, 3, 3, 4, 5, 3, 4, 5, 6, 3, 4, 3, 4, 5, 6, 7, 3, 4, 7, 3, 4, 3, 4, 3, 4, 5, 6, 3, 4, 1, 2, 8, 8, 10, 10, 11, 7, 3, 4, 5, 6, 3, 4, 5, 6, 11, 5, 7, 10, 7, 3, 3, 4, 3, 4, 5, 6, 1, 2, 32, 9, 11, 12, 15, 16, 3, 4, 5, 6, 18, 7, 5, 9, 11, 8, 24, 10, 3, 3, 4, 5, 6, 8, 3, 4, 9, 6, 12, 46, 39, 3, 3, 3, 4, 1, 2, 4, 28, 6, 20, 10, 1, 2, 23, 7, 3, 3, 3, 4, 5, 6, 8, 8, 10, 3, 4, 5, 6, 3, 4, 32, 3, 4, 7, 6, 9, 22, 18, 15, 7, 14, 9, 13, 20, 18, 3, 4, 9, 6, 23, 9, 25, 14, 30, 5, 14, 7, 8, 9, 10, 32, 12, 34, 7, 44, 9, 38, 3, 4, 21, 5, 30, 7, 8, 9, 10, 28, 12, 26, 14, 28, 7, 40, 9, 36, 13, 3, 3, 4, 6, 6, 8, 15, 10, 22, 3, 4, 20, 3, 4, 11, 6, 32, 5, 3, 4, 5, 6, 10, 8, 12, 10, 16, 3, 4, 15, 6, 19, 22, 3, 4, 65, 6, 15, 16, 7, 30, 7, 20, 9, 11, 33, 14, 15, 14, 15, 16, 11, 18, 13, 13, 22, 24, 3, 4, 17, 5, 21, 21, 7, 30, 9, 26, 5, 25, 7, 3, 4, 10, 6, 12, 69, 14, 17, 3, 4, 18, 3, 4, 3, 4, 5, 6, 34, 8, 21, 10, 49, 12, 11, 26, 17, 13, 13, 16, 11, 5, 48, 20, 8, 15, 10, 24, 3, 4, 3, 4, 3, 4, 15, 6, 5, 26, 1, 2, 9, 10, 52, 12, 55, 14, 17, 27, 13, 15, 5, 34, 7, 8, 9, 3, 4, 12, 3, 4, 3, 4, 3, 4, 11, 6, 13, 10, 44, 12, 115, 36, 63, 35, 5, 22, 3, 4, 5, 6, 54, 8, 11, 10, 3, 4, 15, 6, 11, 36, 3, 4, 15, 6, 11, 24, 51, 20, 15, 16, 56, 24, 13, 11, 31, 22, 11, 13, 37, 37, 15, 13, 44, 30, 13, 20, 29, 22, 3, 4, 7, 6, 9, 16, 26, 15, 16, 14, 15, 16, 20, 15, 16, 20, 5, 7, 7, 8, 9, 10, 24, 12, 14, 14, 29, 58, 18, 18, 44, 80, 104, 43, 25, 73, 11, 61, 34, 37, 15, 7, 5, 9, 3, 4, 9, 6, 5, 12, 7, 8, 9, 10, 39, 3, 4, 14, 6, 50, 44, 18, 37, 69, 60, 63, 50, 38, 111, 37, 29, 25, 11, 77, 17, 43, 15, 16, 11, 33, 83, 19, 3, 4, 3, 4, 89, 6, 35, 10, 44, 12, 39, 31, 51, 7, 50, 9, 37, 58, 3, 4, 11, 6, 28, 31, 3, 4, 76, 6, 29, 13, 36, 22, 5, 24, 7, 8, 3, 4, 5, 6, 97, 8, 26, 10, 13, 12, 33, 19, 63, 26, 26, 28, 21, 5, 3, 4, 8, 6, 10, 7, 12, 9, 72, 35, 24, 13, 3, 4, 21, 6, 18, 19, 56, 21, 25, 28, 78, 40, 26, 27, 11, 13, 15, 1, 2, 16, 15, 16, 33, 5, 38, 20, 8, 24, 10, 24, 12, 30, 7, 30, 9, 30, 59, 35, 36, 5, 21, 31, 8, 18, 10, 11, 12, 28, 3, 3, 4, 6, 5, 45, 52, 8, 22, 10, 56, 12, 16, 15, 16, 102, 15, 13, 5, 5, 24, 8, 8, 10, 10, 11, 3, 4, 30, 6, 26, 17, 28, 43, 72, 7, 22, 3, 4, 35, 6, 13, 3, 4, 35, 6, 8, 15, 3, 4, 12, 6, 20, 7, 26, 9, 24, 25, 33, 3, 4, 52, 6, 51, 18, 5, 13, 5, 8, 29, 8, 15, 10, 11, 12, 50, 20, 3, 4, 26, 6, 26, 15, 16, 5, 49, 21, 8, 25, 10, 16, 12, 80, 28, 20, 7, 16, 5, 13, 63, 8, 13, 10, 37, 12, 25, 18, 42, 3, 4, 30, 6, 76, 28, 5, 5, 16, 8, 8, 3, 4, 11, 6, 51, 24, 25, 27, 17, 33, 63, 15, 15, 16, 33, 29, 20, 20, 38, 59, 24, 24, 54, 5, 35, 34, 8, 17, 7, 93, 9, 33, 25, 67, 13, 3, 4, 91, 6, 18, 33, 52, 3, 4, 33, 6, 27, 26, 50, 3, 4, 17, 6, 73, 15, 16, 5, 36, 5, 8, 23, 8, 11, 10, 11, 12, 29, 65, 17, 30, 27, 5, 56, 22, 8, 22, 10, 40, 12, 55, 25, 38, 39, 13, 148, 34, 70, 80, 33, 25, 65, 21, 13, 81, 60, 13, 15, 16, 19, 44, 21, 20, 134, 21, 43, 24, 25, 13, 26, 37, 28, 30, 42, 70, 33, 21, 19, 38, 36, 53, 26, 42, 28, 11, 27, 44, 38, 49, 25, 13, 15, 13, 35, 54, 7, 20, 9, 13, 128, 21, 7, 14, 9, 61, 26, 18, 13, 14, 21, 52, 5, 18, 19, 8, 21, 10, 11, 12, 42, 26, 27, 25, 17, 15, 16, 38, 42, 22, 20, 15, 16, 38, 3, 4, 20, 6, 16, 32, 24, 34, 20, 54, 92, 67, 15, 7, 50, 9, 13, 17, 30, 5, 14, 9, 7, 77, 9, 73, 12, 29, 13, 14, 18, 28, 5, 18, 34]

private def checkOne (n : ℕ) : Bool :=
  let k := witnessK.getD n 0
  let s := 6 * phiTab.getD k 0 + phiTab.getD (n - k) 0
  0 < k && k < n && (s % 12 == 0) && ((s / 12) ∈ goodMs)

private lemma checkAll : (List.range 974).all (fun i => checkOne (i + 27)) = true := by
  decide +kernel

private lemma set_finite (n : ℕ) : {t : ℕ | P n t}.Finite := by
  refine (Finset.range n).finite_toSet.subset ?_
  intro k hk
  simp only [Finset.mem_coe, Finset.mem_range]
  exact hk.2.1

theorem h1 : OMA.R_oeis_a236358_R1.H1 := by
  intro n hn26 hn1000
  have hck := List.all_eq_true.mp checkAll (n - 27) (List.mem_range.mpr (by omega))
  rw [show n - 27 + 27 = n by omega] at hck
  unfold checkOne at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨⟨⟨hk0, hkn⟩, hmod⟩, hm_mem⟩ := hck
  set k := witnessK.getD n 0
  have hpk := phiTab_getD k (by omega)
  have hpnk := phiTab_getD (n - k) (by omega)
  rw [hpk, hpnk] at hmod hm_mem
  unfold a
  exact (Set.ncard_pos (set_finite n)).mpr
    ⟨k, hk0, hkn, Nat.dvd_of_mod_eq_zero hmod, goodM_prime _ hm_mem⟩

end OMA.P_oeis_a236358_R1_H1

theorem OMA.solution : OMA.R_oeis_a236358_R1.H1 :=
  OMA.P_oeis_a236358_R1_H1.h1
