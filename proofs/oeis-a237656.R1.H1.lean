import OMAReductions.R_oeis_a237656_R1

/- The odd-prime sieve and 256-bit population count below are
adapted from the merged proofs/OeisA237578.conjecture_3.R1.H1.lean, Apache-2.0.
The square counts, lower bounds and residue witnesses are certificates for A237656. -/

namespace OMA.A237656Prefix

private def M : Nat := 614942
private def ALL_ONES : Nat := (1 <<< M) - 1
private def SMALL_ODD_PRIMES : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109]

private def geom (p q : Nat) : Nat :=
  ((1 <<< (p * q)) - 1) / ((1 <<< p) - 1)

private def strikeMask (p : Nat) : Nat :=
  let s := (p * p - 1) / 2
  let q := (M - 1 - s) / p + 1
  (geom p q <<< s) &&& ALL_ONES

private def P_MASK : Nat :=
  SMALL_ODD_PRIMES.foldl (fun acc p => acc &&& (ALL_ONES ^^^ strikeMask p)) (ALL_ONES - 1)

private def M1   : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
private def M2   : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
private def M4   : Nat := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
private def M8   : Nat := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
private def M16  : Nat := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
private def M32  : Nat := 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
private def M64  : Nat := 0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
private def M128 : Nat := 0x00000000000000000000000000000000ffffffffffffffffffffffffffffffff
private def MASK256 : Nat := (1 <<< 256) - 1

private def swarStep (w mask x : Nat) : Nat :=
  (x &&& mask) + ((x >>> w) &&& mask)

private def pop256 (x : Nat) : Nat :=
  let x := swarStep 1 M1 x
  let x := swarStep 2 M2 x
  let x := swarStep 4 M4 x
  let x := swarStep 8 M8 x
  let x := swarStep 16 M16 x
  let x := swarStep 32 M32 x
  let x := swarStep 64 M64 x
  swarStep 128 M128 x

private def geomSum (p : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => geomSum p q + 2 ^ (p * q)

private lemma geomSum_lt (p : Nat) (hp : 1 ≤ p) : ∀ q, geomSum p q < 2 ^ (p * q)
  | 0 => by simp [geomSum]
  | q + 1 => by
    have ih := geomSum_lt p hp q
    have h1 : 2 ^ (p * q) + 2 ^ (p * q) = 2 ^ (p * q + 1) := by
      rw [Nat.pow_succ]; omega
    have h2 : 2 ^ (p * q + 1) ≤ 2 ^ (p * (q + 1)) :=
      Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_succ]; omega)
    dsimp [geomSum]
    omega

private lemma geomSum_mul (p : Nat) (hp : 1 ≤ p) :
    ∀ q, geomSum p q * (2 ^ p - 1) = 2 ^ (p * q) - 1
  | 0 => by simp [geomSum]
  | q + 1 => by
    have ih := geomSum_mul p hp q
    have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2pq : 1 ≤ 2 ^ (p * q) := Nat.one_le_two_pow
    have hmul : 2 ^ (p * q) * (2 ^ p - 1) = 2 ^ (p * (q + 1)) - 2 ^ (p * q) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, ← Nat.mul_succ]
    have hle : 2 ^ (p * q) ≤ 2 ^ (p * (q + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left p (Nat.le_succ q))
    dsimp [geomSum]
    rw [Nat.add_mul, ih, hmul]
    omega

private lemma geom_eq_geomSum (p : Nat) (hp : 1 ≤ p) (q : Nat) : geom p q = geomSum p q := by
  unfold geom
  simp only [Nat.shiftLeft_eq, one_mul]
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
    omega
  exact Nat.div_eq_of_eq_mul_left hpos (geomSum_mul p hp q).symm

private lemma testBit_add_two_pow {a k t : Nat} (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit t = (a.testBit t || decide (t = k)) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hlt : t < k
  · have hne : t ≠ k := by omega
    have hpow : 2 ^ k = 2 ^ t * 2 ^ (k - t) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    have h2 : 2 ∣ 2 ^ (k - t) := by
      have : k - t = (k - t - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
    obtain ⟨c, hc⟩ := h2
    rw [hc]
    simp [hne, Nat.add_mul_mod_self_left]
  · by_cases heq : t = k
    · subst heq
      have hdiv : (a + 2 ^ t) / 2 ^ t = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos t), Nat.div_eq_of_lt ha]
      simp [hdiv]
    · have hgt : k + 1 ≤ t := by omega
      have hlt2 : a + 2 ^ k < 2 ^ t := by
        calc a + 2 ^ k < 2 ^ k + 2 ^ k := Nat.add_lt_add_right ha _
          _ = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hgt
      have hlt1 : a < 2 ^ t := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
      simp [Nat.div_eq_of_lt hlt2, Nat.div_eq_of_lt hlt1, heq]

private lemma testBit_geomSum (p : Nat) (hp : 1 ≤ p) :
    ∀ q t, (geomSum p q).testBit t = decide (t < p * q ∧ t % p = 0)
  | 0, t => by simp [geomSum]
  | q + 1, t => by
    dsimp [geomSum]
    rw [testBit_add_two_pow (geomSum_lt p hp q), testBit_geomSum p hp q t]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left p (Nat.le_succ q)), h2⟩
      · exact ⟨by rw [Nat.mul_succ]; omega, Nat.mul_mod_right p q⟩
    · rintro ⟨hlt, hmod⟩
      by_cases h : t < p * q
      · exact Or.inl ⟨h, hmod⟩
      · right
        have hge : p * q ≤ t := Nat.not_lt.mp h
        have hlt' : t < p * q + p := by rwa [Nat.mul_succ] at hlt
        have hsub : (t - p * q) % p = 0 := by
          have : t = t - p * q + p * q := by omega
          rw [this, Nat.add_mul_mod_self_left] at hmod
          exact hmod
        have hsmall : t - p * q < p := by omega
        rw [Nat.mod_eq_of_lt hsmall] at hsub
        omega

private lemma testBit_two_pow_sub_one (n i : Nat) :
    (2 ^ n - 1).testBit i = decide (i < n) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : i < n
  · have hpow : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt h)]
    have hpos : 1 ≤ 2 ^ (n - i) := Nat.one_le_two_pow
    have hdiv : (2 ^ n - 1) / 2 ^ i = 2 ^ (n - i) - 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_sub_right_distrib, Nat.one_mul, ← hpow]
        have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        omega
      · rw [Nat.sub_add_cancel hpos, ← hpow]
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
    rw [hdiv]
    have h2 : 2 ∣ 2 ^ (n - i) := by
      have : n - i = (n - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    obtain ⟨c, hc⟩ := h2
    have hcpos : 1 ≤ c := by omega
    have hmod : (2 * c - 1) % 2 = 1 := by omega
    rw [hc, hmod]
    simp [h]
  · have hlt : 2 ^ n - 1 < 2 ^ i := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp h)
      omega
    simp [Nat.div_eq_of_lt hlt, h]

private lemma testBit_ALL_ONES {i : Nat} (hi : i < M) : ALL_ONES.testBit i = true := by
  unfold ALL_ONES
  simp only [Nat.shiftLeft_eq, one_mul, testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hi

private lemma testBit_ALL_ONES_sub_one {i : Nat} (hi : i < M) :
    (ALL_ONES - 1).testBit i = decide (1 ≤ i) := by
  have h2 : ALL_ONES - 1 = 2 * (2 ^ (M - 1) - 1) := by
    unfold ALL_ONES
    simp only [Nat.shiftLeft_eq, one_mul]
    have hM : M = (M - 1) + 1 := by decide
    conv_lhs => rw [hM, Nat.pow_succ]
    have : 1 ≤ 2 ^ (M - 1) := Nat.one_le_two_pow
    omega
  rw [h2]
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ j =>
    have hj : j < M - 1 := by omega
    simp only [Nat.testBit_succ, Nat.mul_div_right _ (by omega : 0 < 2),
      testBit_two_pow_sub_one]
    simp [hj]

private lemma testBit_strikeMask {p i : Nat} (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p)
    (_hp_sq : p * p ≤ 2 * M - 1) (hi : i < M) :
    (strikeMask p).testBit i = decide (p * p ≤ 2 * i + 1 ∧ p ∣ (2 * i + 1)) := by
  unfold strikeMask
  dsimp only
  set s := (p * p - 1) / 2
  set q := (M - 1 - s) / p + 1
  rw [Nat.testBit_land, testBit_ALL_ONES hi, Bool.and_true, Nat.testBit_shiftLeft]
  rw [geom_eq_geomSum p (by omega), testBit_geomSum p (by omega)]
  have hs : 2 * s + 1 = p * p := by
    have hpp : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]
    omega
  have hq : M - 1 - s < p * q := by
    have hlt := Nat.lt_div_mul_add (a := M - 1 - s) (b := p) (by omega)
    have : (M - 1 - s) / p * p + p = p * q := by
      dsimp [q]; rw [Nat.mul_succ, Nat.mul_comm]
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hsi, _, hmod⟩
    refine ⟨by omega, ?_⟩
    have hdvd : p ∣ i - s := Nat.dvd_of_mod_eq_zero hmod
    have hdvd2 : p ∣ 2 * (i - s) := dvd_mul_of_dvd_right hdvd 2
    have heq : 2 * i + 1 = 2 * (i - s) + p * p := by omega
    rw [heq]
    exact dvd_add hdvd2 (dvd_mul_left p p)
  · rintro ⟨hle, hdvd⟩
    have hsi : s ≤ i := by omega
    have hlt : i - s < p * q := by omega
    refine ⟨hsi, hlt, ?_⟩
    have heq : 2 * (i - s) + p * p = 2 * i + 1 := by omega
    have hdvd2 : p ∣ 2 * (i - s) := (Nat.dvd_add_left (dvd_mul_left p p)).mp (heq.symm ▸ hdvd)
    have hcop : Nat.Coprime p 2 := by
      rw [Nat.coprime_comm]
      exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
    exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hdvd2)

private lemma testBit_foldl_sieve (ps : List Nat) (init : Nat) (i : Nat) (hi : i < M) :
    (ps.foldl (fun acc p => acc &&& (ALL_ONES ^^^ strikeMask p)) init).testBit i =
      (init.testBit i && ps.all (fun p => !(strikeMask p).testBit i)) := by
  induction ps generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.all_cons]
    rw [ih, Nat.testBit_land, Nat.testBit_xor, testBit_ALL_ONES hi, Bool.true_xor, Bool.and_assoc]

private def TINY_PRIMES : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isSmallOddPrime (p : Nat) : Bool :=
  (3 <= p) && (p % 2 == 1) && TINY_PRIMES.all (fun d => (p < d * d) || (p % d != 0))

private lemma tiny_mem_of_prime {q : Nat} (hq : Nat.Prime q) (hodd : q % 2 = 1) (hlt : q < 35) :
    q ∈ TINY_PRIMES := by
  have h2 := hq.two_le
  have hcases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9 ∨ q = 11 ∨ q = 13 ∨ q = 15 ∨ q = 17 ∨
      q = 19 ∨ q = 21 ∨ q = 23 ∨ q = 25 ∨ q = 27 ∨ q = 29 ∨ q = 31 ∨ q = 33 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | decide
    | (exfalso; revert hq; decide)

private lemma isSmallOddPrime_iff {p : Nat} (hp3 : 3 ≤ p) (hodd : p % 2 = 1) (hlt : p < 1207) :
    isSmallOddPrime p = true ↔ Nat.Prime p := by
  unfold isSmallOddPrime
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨_, _⟩, hall⟩
    by_contra hnp
    have hp1 : p ≠ 1 := by omega
    have hqp : p.minFac.Prime := Nat.minFac_prime hp1
    have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
      simpa [sq] using this
    have hqodd : p.minFac % 2 = 1 := by
      rcases hqp.eq_two_or_odd with h2 | hqodd
      · rw [h2] at hdvd; omega
      · exact hqodd
    have hqlt : p.minFac < 35 := by
      by_contra hge
      have : 35 * 35 ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmem : p.minFac ∈ TINY_PRIMES := tiny_mem_of_prime hqp hqodd hqlt
    rcases hall p.minFac hmem with hgt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨⟨hp3, hodd⟩, fun d hd => ?_⟩
    have hd3 : 3 ≤ d := by
      simp only [TINY_PRIMES, List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases hgt : p < d * d
    · exact Or.inl hgt
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith

private def checkSmallPrimes : Bool :=
  SMALL_ODD_PRIMES.all (fun p =>
    isSmallOddPrime p && (3 <= p) && (p % 2 == 1) && (p < 1207) && (p * p <= 2 * M - 1))

private def checkSmallPrimesComplete : Bool :=
  (List.range 602).all (fun j =>
    let p := 2 * j + 3
    !(isSmallOddPrime p && decide (p * p ≤ 2 * M - 1)) || SMALL_ODD_PRIMES.contains p)

private theorem checkSmallPrimes_true : checkSmallPrimes = true := by decide +kernel
private theorem checkSmallPrimesComplete_true : checkSmallPrimesComplete = true := by decide +kernel

private lemma smallOddPrimes_prop {p : Nat} (hp : p ∈ SMALL_ODD_PRIMES) :
    Nat.Prime p ∧ 3 ≤ p ∧ p % 2 = 1 ∧ p * p ≤ 2 * M - 1 := by
  have h := List.all_eq_true.mp checkSmallPrimes_true p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hisp, hp3⟩, hodd⟩, hlt⟩, hsq⟩
  exact ⟨(isSmallOddPrime_iff hp3 hodd hlt).mp hisp, hp3, hodd, hsq⟩

private lemma smallOddPrimes_mem {p : Nat} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    (hsq : p * p ≤ 2 * M - 1) : p ∈ SMALL_ODD_PRIMES := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hlt : p < 1207 := by
    by_contra hge
    have : 1207 * 1207 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    have hM : 2 * M - 1 = 1229883 := by decide
    omega
  set j := (p - 3) / 2
  have hj : j ∈ List.range 602 := List.mem_range.mpr (by omega)
  have hp_eq : 2 * j + 3 = p := by omega
  have h := List.all_eq_true.mp checkSmallPrimesComplete_true j hj
  dsimp only at h
  rw [hp_eq] at h
  have hisp : isSmallOddPrime p = true := (isSmallOddPrime_iff hp3 hodd hlt).mpr hp
  simp only [hisp, decide_eq_true hsq, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_eq_mem,
    decide_eq_true_eq] at h
  exact h

private lemma testBit_P_MASK {i : Nat} (hi : i < M) :
    P_MASK.testBit i = true ↔ Nat.Prime (2 * i + 1) := by
  unfold P_MASK
  rw [testBit_foldl_sieve _ _ i hi, testBit_ALL_ONES_sub_one hi]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hi1, hall⟩
    by_contra hnp
    set m := 2 * i + 1
    have hm1 : m ≠ 1 := by omega
    have hpm : m.minFac.Prime := Nat.minFac_prime hm1
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hsq : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
      simpa [sq] using this
    have hodd : m.minFac % 2 = 1 := by
      rcases hpm.eq_two_or_odd with h2 | hodd
      · rw [h2] at hdvd
        omega
      · exact hodd
    have hmem : m.minFac ∈ SMALL_ODD_PRIMES :=
      smallOddPrimes_mem hpm hodd (by omega)
    have ⟨_, hp3, hpodd, hpsq⟩ := smallOddPrimes_prop hmem
    have hfalse := hall m.minFac hmem
    rw [testBit_strikeMask hpodd hp3 hpsq hi] at hfalse
    have htr : decide (m.minFac * m.minFac ≤ m ∧ m.minFac ∣ m) = true :=
      decide_eq_true ⟨hsq, hdvd⟩
    rw [hfalse] at htr
    cases htr
  · intro hp
    refine ⟨?_, ?_⟩
    · have := hp.two_le; omega
    · intro p hmem
      have ⟨hp_prime, hp3, hpodd, hpsq⟩ := smallOddPrimes_prop hmem
      rw [testBit_strikeMask hpodd hp3 hpsq hi]
      simp only [decide_eq_false_iff_not, not_and]
      intro hle hdvd
      rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | hpeq
      · omega
      · nlinarith


private def bitCount (n x : Nat) : Nat :=
  (Finset.range n).sum (fun i => if x.testBit i then 1 else 0)

private lemma bitCount_zero (x : Nat) : bitCount 0 x = 0 := by
  simp [bitCount]

private lemma bitCount_one (x : Nat) : bitCount 1 x = x % 2 := by
  simp only [bitCount, Finset.range_one, Finset.sum_singleton, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

private lemma bitCount_le (n x : Nat) : bitCount n x ≤ n := by
  unfold bitCount
  calc (Finset.range n).sum (fun i => if x.testBit i then 1 else 0)
      ≤ (Finset.range n).sum (fun _ => 1) := Finset.sum_le_sum (fun _ _ => by split <;> omega)
    _ = n := by simp

private lemma bitCount_add (a b x : Nat) :
    bitCount (a + b) x = bitCount a x + bitCount b (x >>> a) := by
  unfold bitCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private lemma bitCount_mod_two_pow (n k x : Nat) (h : n ≤ k) :
    bitCount n (x % 2 ^ k) = bitCount n x := by
  unfold bitCount
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.testBit_mod_two_pow]
  have hi' : i < k := Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) h
  simp [hi']

private lemma bitCount_of_lt_two_pow {n k x : Nat} (h : k ≤ n) (hx : x < 2 ^ k) :
    bitCount n x = bitCount k x := by
  have hsplit : n = k + (n - k) := by omega
  rw [hsplit, bitCount_add]
  have hzero : x >>> k = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
  rw [hzero]
  simp [bitCount]

private def lane (w x j : Nat) : Nat := (x >>> (w * j)) % 2 ^ w

private def swarMask (w : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (2 ^ w - 1) + swarMask w k * 2 ^ (2 * w)

private lemma land_add_mul_two_pow {d a b m n : Nat} (ha : a < 2 ^ d) (hm : m < 2 ^ d) :
    (a + b * 2 ^ d) &&& (m + n * 2 ^ d) = (a &&& m) + (b &&& n) * 2 ^ d := by
  apply Nat.eq_of_testBit_eq
  intro t
  have h_am : a &&& m < 2 ^ d := by
    calc a &&& m ≤ a := Nat.and_le_left
      _ < 2 ^ d := ha
  have htest : ∀ u v : Nat, u < 2 ^ d →
      (u + v * 2 ^ d).testBit t = if t < d then u.testBit t else v.testBit (t - d) := by
    intro u v hu
    rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hu]
  rw [Nat.testBit_land, htest a b ha, htest m n hm, htest (a &&& m) (b &&& n) h_am]
  split
  · rw [Nat.testBit_land]
  · rw [Nat.testBit_land]

private lemma swarStep_swarMask_succ (w k x : Nat) :
    swarStep w (swarMask w (k + 1)) x =
      (x % 2 ^ w + (x % 2 ^ (2 * w)) / 2 ^ w) +
        swarStep w (swarMask w k) (x >>> (2 * w)) * 2 ^ (2 * w) := by
  set x0 := x % 2 ^ (2 * w)
  set xr := x / 2 ^ (2 * w)
  have hx0_lt : x0 < 2 ^ (2 * w) := Nat.mod_lt x (Nat.two_pow_pos _)
  have hx_eq : x = x0 + xr * 2 ^ (2 * w) := by
    rw [Nat.mul_comm, Nat.mod_add_div]
  have hmask_lo : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h1 : x &&& swarMask w (k + 1) =
      (x % 2 ^ w) + (xr &&& swarMask w k) * 2 ^ (2 * w) := by
    conv_lhs => rw [hx_eq]
    dsimp only [swarMask]
    rw [land_add_mul_two_pow hx0_lt hmask_lo, Nat.and_two_pow_sub_one_eq_mod]
    have hmod : x0 % 2 ^ w = x % 2 ^ w := by
      have hdvd : 2 ^ w ∣ 2 ^ (2 * w) := Nat.pow_dvd_pow 2 (by omega)
      exact Nat.mod_mod_of_dvd x hdvd
    rw [hmod]
  have hshift : x >>> w =
      (x0 / 2 ^ w + (xr % 2 ^ w) * 2 ^ w) + (xr >>> w) * 2 ^ (2 * w) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; ring_nf
    have hx_eq2 : x = x0 + (xr % 2 ^ w) * 2 ^ (2 * w) + (xr / 2 ^ w) * 2 ^ w * 2 ^ (2 * w) := by
      have hxr : xr = xr % 2 ^ w + xr / 2 ^ w * 2 ^ w := by
        rw [Nat.mul_comm (xr / 2 ^ w), Nat.mod_add_div]
      calc x = x0 + xr * 2 ^ (2 * w) := hx_eq
        _ = x0 + (xr % 2 ^ w + xr / 2 ^ w * 2 ^ w) * 2 ^ (2 * w) := by rw [← hxr]
        _ = x0 + (xr % 2 ^ w) * 2 ^ (2 * w) + (xr / 2 ^ w) * 2 ^ w * 2 ^ (2 * w) := by ring
    have hdiv1 : (x0 + (xr % 2 ^ w) * 2 ^ (2 * w) + (xr / 2 ^ w) * 2 ^ w * 2 ^ (2 * w)) / 2 ^ w =
        x0 / 2 ^ w + (xr % 2 ^ w) * 2 ^ w + (xr / 2 ^ w) * 2 ^ (2 * w) := by
      have hA : (xr % 2 ^ w) * 2 ^ (2 * w) = ((xr % 2 ^ w) * 2 ^ w) * 2 ^ w := by
        rw [hpow]; ring
      have hB : (xr / 2 ^ w) * 2 ^ w * 2 ^ (2 * w) = ((xr / 2 ^ w) * 2 ^ (2 * w)) * 2 ^ w := by ring
      rw [hA, hB, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos w)]
    rw [hx_eq2, hdiv1]
  have hlo2_lt : x0 / 2 ^ w + (xr % 2 ^ w) * 2 ^ w < 2 ^ (2 * w) := by
    have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; ring_nf
    have hdiv_lt : x0 / 2 ^ w < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← hpow]
      exact hx0_lt
    have hmod_lt : xr % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    rw [hpow]
    have h1 : xr % 2 ^ w + 1 ≤ 2 ^ w := hmod_lt
    calc x0 / 2 ^ w + xr % 2 ^ w * 2 ^ w
        < 2 ^ w + xr % 2 ^ w * 2 ^ w := Nat.add_lt_add_right hdiv_lt _
      _ = (xr % 2 ^ w + 1) * 2 ^ w := by ring
      _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h1
  have h2 : (x >>> w) &&& swarMask w (k + 1) =
      x0 / 2 ^ w + ((xr >>> w) &&& swarMask w k) * 2 ^ (2 * w) := by
    rw [hshift]
    dsimp only [swarMask]
    rw [land_add_mul_two_pow hlo2_lt hmask_lo, Nat.and_two_pow_sub_one_eq_mod,
      Nat.add_mul_mod_self_right]
    have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; ring_nf
    have hdiv_lt : x0 / 2 ^ w < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← hpow]
      exact hx0_lt
    rw [Nat.mod_eq_of_lt hdiv_lt]
  unfold swarStep
  rw [h1, h2]
  have hxr_shift : x >>> (2 * w) = xr := by rw [Nat.shiftRight_eq_div_pow]
  rw [hxr_shift]
  ring

private lemma swarStep_lanes (w : Nat) :
    ∀ k x, x < 2 ^ (2 * w * k) →
      (∀ j < k, lane w x (2 * j) + lane w x (2 * j + 1) < 2 ^ (2 * w)) →
      let y := swarStep w (swarMask w k) x
      y < 2 ^ (2 * w * k) ∧ ∀ j < k, lane (2 * w) y j = lane w x (2 * j) + lane w x (2 * j + 1)
  | 0, x, _, _ => by
    simp [swarStep, swarMask]
  | k + 1, x, hx, hsum => by
    dsimp only
    rw [swarStep_swarMask_succ]
    set s0 := x % 2 ^ w + (x % 2 ^ (2 * w)) / 2 ^ w
    set xr := x >>> (2 * w)
    have hpow_mul : 2 ^ (2 * w * (k + 1)) = 2 ^ (2 * w * k) * 2 ^ (2 * w) := by
      rw [Nat.mul_succ, Nat.pow_add]
    have hxr_lt : xr < 2 ^ (2 * w * k) := by
      dsimp [xr]
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hpow_mul]
      exact hx
    have hs0_eq : s0 = lane w x 0 + lane w x 1 := by
      dsimp only [s0]
      unfold lane
      simp only [Nat.mul_zero, Nat.mul_one, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
      have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; ring_nf
      have hdiv : (x % 2 ^ (2 * w)) / 2 ^ w = (x / 2 ^ w) % 2 ^ w := by
        rw [hpow, Nat.mod_mul_right_div_self]
      rw [hdiv]
    have hs0_lt : s0 < 2 ^ (2 * w) := hs0_eq ▸ hsum 0 (Nat.succ_pos k)
    have hlane_xr : ∀ m, lane w xr m = lane w x (m + 2) := by
      intro m
      unfold lane
      dsimp [xr]
      rw [← Nat.shiftRight_add, show 2 * w + w * m = w * (m + 2) by ring]
    have hsum_xr : ∀ j < k, lane w xr (2 * j) + lane w xr (2 * j + 1) < 2 ^ (2 * w) := by
      intro j hj
      rw [hlane_xr, hlane_xr]
      have := hsum (j + 1) (Nat.succ_lt_succ hj)
      simpa [show 2 * (j + 1) = 2 * j + 2 by ring,
        show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring] using this
    obtain ⟨hy_lt, hy_lanes⟩ := swarStep_lanes w k xr hxr_lt hsum_xr
    set yr := swarStep w (swarMask w k) xr
    constructor
    · rw [hpow_mul]
      have : yr + 1 ≤ 2 ^ (2 * w * k) := hy_lt
      calc s0 + yr * 2 ^ (2 * w) < 2 ^ (2 * w) + yr * 2 ^ (2 * w) := Nat.add_lt_add_right hs0_lt _
        _ = (yr + 1) * 2 ^ (2 * w) := by ring
        _ ≤ 2 ^ (2 * w * k) * 2 ^ (2 * w) := Nat.mul_le_mul_right _ this
    · intro j hj
      cases j with
      | zero =>
        unfold lane
        simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hs0_lt]
        exact hs0_eq
      | succ j' =>
        have hj' : j' < k := Nat.lt_of_succ_lt_succ hj
        have hdiv : (s0 + yr * 2 ^ (2 * w)) >>> (2 * w * (j' + 1)) = yr >>> (2 * w * j') := by
          rw [show 2 * w * (j' + 1) = 2 * w + 2 * w * j' by ring, Nat.shiftRight_add,
            Nat.shiftRight_eq_div_pow (s0 + yr * 2 ^ (2 * w)),
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hs0_lt, Nat.zero_add]
        have hstep : lane (2 * w) (s0 + yr * 2 ^ (2 * w)) (j' + 1) = lane (2 * w) yr j' := by
          unfold lane; rw [hdiv]
        rw [hstep, hy_lanes j' hj', hlane_xr, hlane_xr]
        simp only [show 2 * (j' + 1) = 2 * j' + 2 by ring]

private lemma swarStep_bitCount {w k x x0 : Nat} (_hw : 1 ≤ w)
    (hx : x < 2 ^ (2 * w * k))
    (hlane : ∀ j < 2 * k, lane w x j = bitCount w (x0 >>> (w * j))) :
    let y := swarStep w (swarMask w k) x
    y < 2 ^ (2 * w * k) ∧ ∀ j < k, lane (2 * w) y j = bitCount (2 * w) (x0 >>> (2 * w * j)) := by
  have h2w : 2 * w < 2 ^ (2 * w) := Nat.lt_two_pow_self
  have hsum : ∀ j < k, lane w x (2 * j) + lane w x (2 * j + 1) < 2 ^ (2 * w) := by
    intro j hj
    rw [hlane (2 * j) (by omega), hlane (2 * j + 1) (by omega)]
    have h1 := bitCount_le w (x0 >>> (w * (2 * j)))
    have h2 := bitCount_le w (x0 >>> (w * (2 * j + 1)))
    omega
  obtain ⟨hy_lt, hy_lanes⟩ := swarStep_lanes w k x hx hsum
  refine ⟨hy_lt, fun j hj => ?_⟩
  rw [hy_lanes j hj, hlane (2 * j) (by omega), hlane (2 * j + 1) (by omega)]
  have hadd : bitCount (2 * w) (x0 >>> (2 * w * j)) =
      bitCount w (x0 >>> (2 * w * j)) + bitCount w ((x0 >>> (2 * w * j)) >>> w) := by
    rw [show 2 * w = w + w by omega, bitCount_add]
  rw [hadd, ← Nat.shiftRight_add]
  simp only [show w * (2 * j) = 2 * w * j by ring,
    show w * (2 * j + 1) = 2 * w * j + w by ring]

private theorem M1_eq   : M1   = swarMask 1 128 := by decide +kernel
private theorem M2_eq   : M2   = swarMask 2 64  := by decide +kernel
private theorem M4_eq   : M4   = swarMask 4 32  := by decide +kernel
private theorem M8_eq   : M8   = swarMask 8 16  := by decide +kernel
private theorem M16_eq  : M16  = swarMask 16 8  := by decide +kernel
private theorem M32_eq  : M32  = swarMask 32 4  := by decide +kernel
private theorem M64_eq  : M64  = swarMask 64 2  := by decide +kernel
private theorem M128_eq : M128 = swarMask 128 1 := by decide +kernel

private lemma pop256_eq {x : Nat} (hx : x < 2 ^ 256) : pop256 x = bitCount 256 x := by
  unfold pop256
  rw [M1_eq, M2_eq, M4_eq, M8_eq, M16_eq, M32_eq, M64_eq, M128_eq]
  have h0 : ∀ j < 256, lane 1 x j = bitCount 1 (x >>> (1 * j)) := by
    intro j _
    unfold lane
    rw [bitCount_one]
    simp
  obtain ⟨h1_lt, h1⟩ := swarStep_bitCount (w := 1) (k := 128) (by omega) hx h0
  obtain ⟨h2_lt, h2⟩ := swarStep_bitCount (w := 2) (k := 64) (by omega) h1_lt h1
  obtain ⟨h3_lt, h3⟩ := swarStep_bitCount (w := 4) (k := 32) (by omega) h2_lt h2
  obtain ⟨h4_lt, h4⟩ := swarStep_bitCount (w := 8) (k := 16) (by omega) h3_lt h3
  obtain ⟨h5_lt, h5⟩ := swarStep_bitCount (w := 16) (k := 8) (by omega) h4_lt h4
  obtain ⟨h6_lt, h6⟩ := swarStep_bitCount (w := 32) (k := 4) (by omega) h5_lt h5
  obtain ⟨h7_lt, h7⟩ := swarStep_bitCount (w := 64) (k := 2) (by omega) h6_lt h6
  obtain ⟨h8_lt, h8⟩ := swarStep_bitCount (w := 128) (k := 1) (by omega) h7_lt h7
  have hfinal := h8 0 (by omega)
  unfold lane at hfinal
  simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.mod_eq_of_lt h8_lt] at hfinal
  exact hfinal


private lemma primeCounting_eq_one_add_bitCount {m : Nat} (hm2 : 2 ≤ m) (hm_le : m ≤ 1229882) :
    Nat.primeCounting m = 1 + bitCount ((m + 1) / 2) P_MASK := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  set S := (Finset.range (m + 1)).filter Nat.Prime
  set Sodd := (Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ p ≠ 2)
  have hS_eq : S = insert 2 Sodd := by
    ext p
    simp only [S, Sodd, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · exact Or.inr ⟨h1, h2, hp2⟩
    · rintro (rfl | ⟨h1, h2, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨h1, h2⟩
  have h2not : 2 ∉ Sodd := by simp [Sodd]
  rw [hS_eq, Finset.card_insert_of_notMem h2not]
  have hcard : Sodd.card = bitCount ((m + 1) / 2) P_MASK := by
    have hbc : bitCount ((m + 1) / 2) P_MASK =
        ((Finset.range ((m + 1) / 2)).filter (fun i => P_MASK.testBit i = true)).card := by
      unfold bitCount
      rw [Finset.card_filter]
    rw [hbc]
    symm
    apply Finset.card_bij (fun i _ => 2 * i + 1)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hiM : i < M := by unfold M; omega
      simp only [Sodd, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (testBit_P_MASK hiM).mp hi.2, by omega⟩
    · intro i1 _ i2 _ heq; omega
    · intro p hp
      simp only [Sodd, Finset.mem_filter, Finset.mem_range] at hp
      have hodd : p % 2 = 1 := by
        rcases hp.2.1.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hp.2.2
        · exact hodd
      refine ⟨p / 2, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      have hiM : p / 2 < M := by unfold M; omega
      refine ⟨by omega, (testBit_P_MASK hiM).mpr ?_⟩
      have : 2 * (p / 2) + 1 = p := by omega
      rw [this]
      exact hp.2.1
  omega

private def oddLength (k : Nat) : Nat := (k ^ 2 + 1) / 2

private def popBlocks : Nat → Nat → Nat
  | 0, _ => 0
  | b + 1, x => pop256 (x &&& MASK256) + popBlocks b (x >>> 256)

private lemma popBlocks_eq (b x : Nat) : popBlocks b x = bitCount (256 * b) x := by
  induction b generalizing x with
  | zero => simp [popBlocks, bitCount]
  | succ b ih =>
    have hm : x &&& MASK256 = x % 2 ^ 256 := by
      simp only [MASK256, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    rw [popBlocks, hm, pop256_eq (Nat.mod_lt _ (Nat.two_pow_pos _)),
      bitCount_mod_two_pow _ _ _ le_rfl, ih, ← bitCount_add]
    congr 1
    omega

private def gapCount (pm k : Nat) : Nat :=
  let lo := oddLength k
  let len := oddLength (k + 1) - lo
  popBlocks 5 ((pm >>> lo) &&& ((1 <<< len) - 1))

private lemma gap_eq (pm k : Nat) (hk : k < 1109) :
    bitCount (oddLength k) pm + gapCount pm k = bitCount (oddLength (k + 1)) pm := by
  let a := oddLength k
  let b := oddLength (k + 1)
  have hstep : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  have hab : a ≤ b := by dsimp [a, b, oddLength]; rw [hstep]; omega
  have hlen : b - a ≤ 256 * 5 := by dsimp [a, b, oddLength]; rw [hstep]; omega
  change bitCount a pm + popBlocks 5 ((pm >>> a) &&& ((1 <<< (b - a)) - 1)) = bitCount b pm
  rw [popBlocks_eq, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    bitCount_of_lt_two_pow hlen (Nat.mod_lt _ (Nat.two_pow_pos _)),
    bitCount_mod_two_pow _ _ _ le_rfl, ← bitCount_add, Nat.add_sub_of_le hab]

private def oddCounts : Nat := 0x2e68372a2b902dc5b2e1a57037b7cadbbdedca56dadb68ddb202d7df6b5db55fda88ad31968f3b42959ee2ce376676b2ee594d6c92363f3b1acd8b1ac451618bb07b5812abf515f10af345775aba795c98ae0256dbab5af5a43acd6d6472b10557e5aba555aaeac27557aaa7ad515ea77f532ea94d547c6a2c350bfa80f53e229de54e5ca6e4d34ba99154beba5b152b2a947749a6a483521ce8fbf4745a35a5186a8b0b44f5a22ad0f3e868542ada10ed062681fb40689febcfd227d673e189ec8cf40678db3bcf9da84eaf2745339909c814e1b26fab37489b59cd8766b2734fa9a2e4cf4a667332a1990b4c5fe61d7306797e9cbd125d712e2996cecb43e59132c0595b7cab9e549b29be9498ca29a5025277e9378c99b64bc725579264490ee47672332914f48832430320fa903947f7e3eab1ecc8f21c76e63a3f1c8f8e0246dde35d31a628cf4c658a318d182e8bcf45c762d2d16198ac5c540228eb13e889b344b62249911c888a2442d220490fa0878643a3e1c1b0d7e8677c318a17c30b538562c290a1363092d8458420a60f3f0718834ec18460b0b05078241c0ff2070702f78135c07be02cd00da8027bff19fe6cfebe7f1a3f6d5fa66fcaa7e113eebdf63efaa17d13be655f22ef88f7c04bde09edf8f6807afbbd5d5e9e0f47179f5bcda1e5caf26c78f43c5a5e1caf06277efbbd51ddb0ee4f76e3bb531d9a8ec4975e5bad2dd590ea4c74eaba585d1cae86d73f5b9dbdcdd0e66972f4b95b1c9dee46e71f938dc1c5d2e26a70fbb85f5c208e0897005b7e21be10de886f01b7609ba10dc906e0eb6e75b646daa06d15366c1b262d8b46c1db5f05ae92d6c26b24b5745aaaad4de6a2f34f8da6e0d2fc693eb4801a318d109684a340699f46cf2c6758338f59b86cd4866673314597becb69657f32a359422c998649032299906ec7c863ad31b8d8cdcc5fc62c3b1465892cc41a61d2b0cbd8580c24460e63057181c0c06d5ffc2fe157e26bea05f13af6c17a7abcd35e342ef8d76dabafc5d442e839733eb92d5c5b2e1116faeb75b5b722d9c56c06b5965a902d2c1689ab3cc59b0acbb1650eb21458d42c4cd6184b05057f2abde15e18ae9a5715ab7095ab8acdf563d2b031573aab2e55612a96553c4a9715484aa251504ea7b953a1a9b314cd2a5f552c8294894970a45051f228dbd4610a2aa511b2870d42b2a0f1503da80453f529f3d4f66a79753be09d9b4e992730d38b29bf04dc026c8935569a3c4ced265a931f6988c4c12a5f112e9a96e44b44a58a52b80955b4a7ba5235285893cc49afa4bc92528923548ed245a921f49092481323f151ed28f06474b238b51b7c8d56467523221184e8bca45b1a2be515348a3644e6a2595121488a1441d21f850ef087124356a19110bda85904296a132d08ea841441d820d3105e882924116a06fd02ba80f4404a200f4ffbe7f7c3f8c9fae4fcb87dfe3ece1f510f9c87c773e0e9eee8f6c47b083d5c1e96cf3e879953c9c1e36cf0e478243be51dd9cee2276bc3b2a9d7e0eb2c75393a6c9d208e84473c339b39cc34e560725438fc9c69ce29070e738489c0d0dfae6f8137921bb20dce26e0f36dd9b56cd9fc6cab36281afe0d72c6b34356d9a9f0d45069c934b79a464d186686d340a99f10ced6670b335899940cbfe65a332a7993f8c95c6453320098eacc6ba630b315918974c40061b930b21845cc16e606b300c17ee8bec85f142f60979c8bc345dbf2eba174a0b99e5c7b2e1496f58b6ec5b232d67169fcb44c59d72cc6164f0b1d858962c2316000af50575a2b8495aecacc4561b2ae5955ccaa4c54d12a40950b0a7ba5392299e94bb8a53a524b2902146d8a2e4511f286a94230a0864ffb27d013d309dfe4eb32734938609b9a4d7b269a1339c993a4c4925fd12eb096ce4b1e256a12a2c948649fd24d89257c922448c2243a120a88fbc479323a911c208d7646752318117a08b3c455122869131888f4443621f590e9086b44316216410a08848641f520d610578823440d120449010080103fbd1fb88fc907dce3e9d1f280f8547b9c3d8d1ea30f3f079763c701e168efc477643b681d948ebac75523a661d0e0e784733e395a1c8b0e35c713238531c0b8df506f2637531b898db446d0e36461b020d6ec6af6353e1a7e8d2e868f4343b1a008cf186716334819828cb10650a324819060c7386308314418840c3246120304d18090bf5c5f342f62178f8bb745d3e2e6917170b7c45b682d78169c8b40459862c8616230b024579a2b9615ac8ac8055d42aa815390a8e8540629c114c70a54c523428e114570a1c0507227fd13e709e384eb82725137589ac84cfc264c1308097504b3c256b129a093e4498e2490122e090ac47e823ba11c008d40463022df1152889d04480220810e80865c42d421391081883504142206e101d080143fae1fa60fba07cf83e1a1ed20f50879b03c7c1e0d0ef0876a43aee1d4a0e8c87398396c1c830e298709437f01bc30dc806d78365e1afd0d6a06a9834fc1a4e0d0d867ac3384198d0caf064d4321a18dc0c578620830ae18290c0105f502f5417810ba785c942df216ca0b4f859b82c8216130af5057042b22156a0aa08545029d614c50a4c851b0288c141f09f884f20273a137109a684c8825f012d4095604a1824c4123c0909047b0238c11a208bf8454c225610ff086c042b82116106a0821840781ff00fd307d883e441ed00f43078d83be41da40eb40749039b81c8e0e280700037781b6e0d9306b5835381a600d0906728332419500c8a06348312018440c0305f102f0417460b8605b102d0816440b01057182b1015500a8d053782930145c0a1304f9027481370099704bc8255c127a091d0482823a0118e08ae0446821c810b808450413820200fde07d303db81e6c0f06076b03aa01cdc0e380703037281b380d6406950341019b40ca006390311818280be405d902df016980b1c057702b2015300a6e05220286813e409c604cc025b812800914047502300112c08680421020680fe407ce03d501df80ea80734038901ba80d88069c0341019500c60061402f4017100b44058002b1015100a340500026f0130009440482023301120084c040c01f600f300764039001bc00d8806900330018800bc805b802c8015500a4004f802620126008d00444020c00fa00778038c01b400d10063802f8016800ab005080264012200880040001e400e2006800310016c00a8004d002380104007800350017800ac004c0021000e80060002a00110007000280010000500018000400000000
private def oddCount (k : Nat) : Nat := (oddCounts >>> (17 * k)) &&& 0x1ffff

private theorem gapsChecked :
    (List.range 1109).all (fun k =>
      oddCount k + gapCount P_MASK k == oddCount (k + 1)) = true := by decide +kernel

private lemma oddCount_correct {k : Nat} (hk : k < 1110) :
    oddCount k = bitCount (oddLength k) P_MASK := by
  induction k with
  | zero => exact (bitCount_zero P_MASK).symm
  | succ k ih =>
    have hk' : k < 1109 := by omega
    have h := beq_iff_eq.mp (List.all_eq_true.mp gapsChecked k (List.mem_range.mpr hk'))
    rw [← h, ih (by omega), gap_eq _ _ hk']

private def squareCount (k : Nat) : Nat := if k < 2 then 0 else 1 + oddCount k

private lemma squareCount_correct {k : Nat} (hk : k < 1110) :
    squareCount k = Nat.primeCounting (k ^ 2) := by
  unfold squareCount
  split
  · exact (Nat.primeCounting_eq_zero_iff.mpr (by interval_cases k <;> decide)).symm
  · have hsq := Nat.pow_le_pow_left (show k ≤ 1109 by omega) 2
    have hlo := Nat.pow_le_pow_left (show 2 ≤ k by omega) 2
    rw [primeCounting_eq_one_add_bitCount (by omega) (by omega), oddCount_correct hk]
    rfl

private def rootBounds : Nat := 0x4e93a56358cf149c6758ce95956319c27185233a51cf846707c2318ca2f7ca8e7be0f7c9ce9c230739907b9ce631ae6b5cd6b98b6ad6e62dac62d4b5296a62d8c625494a92c53149520e83a0e9418a842128414c4294852148320c6210820
private def rootBound (n : Nat) : Nat := (rootBounds >>> (5 * n)) &&& 31

private def lowerBound (n : Nat) : Nat :=
  if n = 21 then 79 else (rootBound n) ^ 2 + 1

private theorem boundsChecked :
    (List.range 151).all (fun n =>
      decide (n = 21 ∨ (rootBound n < 1110 ∧ squareCount (rootBound n) ≤ n))) = true := by
  decide +kernel

private theorem bound_correct {n : Nat} (hn : n ≤ 150) :
    lowerBound n ≤ Nat.nth Nat.Prime n := by
  apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
  have h := of_decide_eq_true
    (List.all_eq_true.mp boundsChecked n (List.mem_range.mpr (by omega)))
  by_cases he : n = 21
  · subst n
    exact (by decide +kernel : Nat.count Nat.Prime 79 ≤ 21)
  · rw [lowerBound, if_neg he]
    obtain ⟨hk, hle⟩ := h.resolve_left he
    rw [squareCount_correct hk] at hle
    exact hle

private def witnesses : List Nat :=
  [0x0,
    0x1,
    0x2801,
    0x801801,
    0xc00802801,
    0x301000802001,
    0x300300a00805001,
    0x100800302400803801,
    0xe0100880300c00802801,
    0xe0140100d0030160080f001,
    0x28080380100380305200803001,
    0x400280b0100100e00301400806001,
    0xc0240280e0560100e00300e00805001,
    0xa00c0640280c0260100400303a00809001,
    0x1081000c048028090300100880303600803801,
    0x381581300c028028290120101180301000808801,
    0xe02c0880e00c0680281301a0100a80302e0080d801,
    0x4200e03c0581900c0380280a02c0100480302000804001,
    0x1400c00e0680a80b00c0780280e0140101780301a00810801,
    0x201581000e1140e82700c03c0281a0c40102100301200806801,
    0x1a0200e06900e0301a01300c02c0280f0640100500305200808801,
    0x1d0220200d03900e0bc0601000c0ac0281603c0104d80302400804801,
    0x1282702a0200683700e0741a80c00c0400280b0e40100e00301400824801,
    0x24070120580202b80d00e06c0c02500c09c02810016010388030260080f801,
    0x440241880e0560200e05900e1800882600c030028230580103200302e00805001,
    0x1701e0240e82c01c0200b01200e0341481c00c0540282b0620100580302800814001,
    0x501e0560240b8130620201401d00e0480683e00c0640280c02a0101b0030520080c001,
    0x1d80501409a0240782903c0200703200e0681580d00c08002828018010178030160081d801,
    0x50040050800440240c00f0dc0200d80e00e0781089200c048028160a2010088030560080a801,
    0x3702a08c050550600240e01401e0200f82500e04c0d81700c034028120420100600302200805801,
    0x1785a062074050100520243e82305c0200e05300e0381581300c164028410640103c80306800808801,
    0x2c0d05005a084050240200240c84105e0200781400e08c0701800c04c0280d03e0100d80301800818001,
    0x4402c0881604a068050630780240a83e0e20203a80f00e0503200e00c1500281301a0101880302e0080d801,
    0x2905802c250110620580503d0340240802802a0202082100e0741a81400c0a80283c0400100e00308000806001,
    0x2f81202e02c2286502207c05016058024110100680200a84200e03c1401900c038028460c2010068030300080e001,
    0x305381c02402c0b8330600440501b09c024488590200200d02200e0780786e00c11c02814062010248030560081b001,
    0x500300c06c05602c0e02002e1800502709a0240d8160760204488100e0680a80f00c0780280e0580101780301a00810801,
    0x2c0260301084403002c0906f06e0700501105c0243c0500940200804e00e07c1c84500c0b40283301c010540030320081c001,
    0x8d0330520302281d07602c0c012070334050420220242482009a0201581000e1cc1a02700c03c0281a0c40103c80306c00806801,
    0x1340f0190440300984106c02c0e839024154050251600240b81c06a0201402000e0582701b00c0ac0285e02a0100700306800815001,
    0x1a0501887c08e0301a01304402c1f8260a4048050440520240885e02e0200e06900e0408f81600c0900280f0640100a80305600822801,
    0x1a01a2040a02304e0302e01902602c1882a044114050340300242a81105a0200b83f00e0700806e00c0580282001e0101200301c00817801,
    0x1407401a0681c81405e0302482305602c2f81e0a426c050120440240c01d0220205185800e0dc1081000c168028160a2010590030360080a801,
    0x541808b01a0901601a0280300f88111e02c09819072130050600240244b0550300200e82a00e0ec0b87600c25c0281c0860100780307a00807001,
    0x4a0b40a82001a0dc2184007a0303a85905002c3f8130e206405023118024178270560200886900e0741a88200c040028260e40100e00307600824801,
    0xe11a0c42f81501a0a41002d1460300a01a0a602c1b84e0260a0050190aa0240902303c0203001100e0bc1585200c1640283c0640103600301e00810801,
    0xe00e0421081a85701a1800d87604a0301481407002c2788b07604c0501f0d4024140120580202f81e00e0e80c04000c09c0281002e0103880309600835801,
    0x1580b00e0381602702101a054170860360301a83f02802c4981a09a2240502d0f20240f8190240201a02800e0440f02300c188029060200100b80304400807801,
    0x4419c3e80e0560cc0e05901a1800a8260e20300d89b05c02c3202004a068050130520241887c0960202288500e1d8088c900c078028230580103f80302e00885801,
    0xf22a0ec5880e02c0dc2a89201a0ac4101505e0301d02603602c0a06c09e1b80501a026024218590920200901900e0901e01100c0fc02856030010080031aa0080b801,
    0xb80f0a20741600e0680581102701a16c0e05302a0301583e04202c0d8140ba20c0502a0aa0241b0ea04a0201901200e0641481f00c0900285c0620100c00307800814001,
    0x17c1c80f04613c8e80e0981180b02c01a0881c027038030210790a202c228210280dc0502605e0240981a0400202089600e1341701900c044028292200102a8030200080f001,
    0x7a0785880f02e0b41880e0500741c81601a220218690440300a82709e02c1a07c0f4050050570560245e0130760201782000e0482703e00c0640285e05c0101b0030520080c001,
    0x180480d81900f0f405c3680e0d00f41181d01a0d4268980e60301c81503802c300270ea0f0050300360241c0cb0260202e81a00e1c0090a500c0dc0281104a0102280303e00808001,
    0x518670301b01700f0520780b80e0640e82f86901a0582582d0500301885c02a02c0e05908e1d80501409a0240d84a0420201e09200e0681581200c080028600220101780304a0081d801,
    0x403181f0ec0601b80f0762841200e0521302789601a1c40b01d0460303f05d05002c33841038088050350280242f8270360200982100e1002e01a00c164028260400101c00318000848801,
    0x780401c08004a07c0c00f0dc14c1f80e02e0784309201a118358160e40302482306402c0a83e0500b4050ef0440241886514e0200d81300e23c108a500c048028440a2010088030560081a001,
    0x7b0560403f84e0681d82880f0780a83100e10205c3881e01a1284283302c0303981d07602c1181508c2ec050420380240a02207c0202f04c00e1142782700c0840281a12c0103c80317800810001,
    0x2781907a0402a8300561f86800f03007c1280e0960a80b86001a078238240a20302e85705202c1703702a08c050f10760240e0140500201102d00e04c0d8db00c0e8028120420101600302200860801,
    0x2f8420490320403b0fc04c3782600f0560605000e0d80942401701a0a84a01e0b60300b03807802c4181d0520540502e0460241b8ee0280203405700e0880984d00c25c02836024010230030620081f001,
    0x9a1681887c058040658201a23a81a80f0e414c0c00e05607c2285901a1041c8c90f20301a01609e02c178820a4074050400520243e82305c0200e06900e0dc2701300c298028630640107e0030f400808801,
    0x3b0421b01392b06c0400c8310580803180f07425c1300e06a1682801f01a05c180250f40304081e02c02c2088a048188050150be0242e06d0520200a09000e0b82903300c2ec028220360100900327800816801,
    0x881a0da0b4108cd08e0401d8190861f81b00f05816c3780e0300982883a01a07c0b83e0560301283014402c4f0501d00a80502402a0241a04105e0203581400e08c0e06500c04c028480780100d8030500084e801,
    0xa0088400341ac22037042040520320321703800f16a0801f80e0580602a91a01a2c4270170e40301d06405602c0b01e06026c0504609a0241201d0e80205183900e0bc3484900c1680286019e0105900302400826001,
    0x442440897c0500684a863078040108400e20645880f0641d86900e09e2ac0c05901a1ec1882602e030218e016c02c3e81604a078050922b00240a83e12c0203a8f300e0503205e00c150028130520104f0030ee0080d801,
    0x1b0b62c40885e05c1040d0280700401987204215c0c80f1b20b41380e0b40802981801a18c2e8690580301301f06c02c1f87102c20c0501e0560243b01506a0201801d00e0a80a03e00c2dc028870260101180305200809001,
    0x14865036128088460441601e81a05c040140801141041080f08a1c02480e15409c1e02001a0dc190401760300b89b05802c390530620580508413a0241286002a0203b86900e0741a81400c0a8028f112c0100e00317800827001,
    0x486186f07c06c0886c0ee0d01104e0340402e04a05c0a02f80f0321889080e0661043586e01a060468960920302d8170e602c5581f04c340050610c80242201e06c0203506d00e24c1f81d00c254028da060010098030380082b001,
    0x12c0482182308e3a8088850523741783e0440401a0630a41081c80f0500641080e07a1183f86c01a0cc0c0200ee0302f88402e02c2286506407c05016058024358400dc0200a8a800e1d81b04400c050028570c20101f8031a60080e001,
    0x1c0540482f0350ae08c0881b0c214c218291660400d04f11626c1f00f2281a80c80e0421083d88d01a180400180c60301384a07002c3909f0fa1040501f02c024130370580202f81500e1fc5282500c1940281d0560103880302600835801,
    0x4e8e40380483102a0f40c00882303616c260910d00401481a04415c1780f0dc14c2380e0680f8108a501a1681c876030030538202a402c0b8330a40b40504609c024568592340201907b00e0781e09200c20002814062010248030560081b001,
    0xac268240800486685c1dc1ec0888b0b006c6b0440ea0402803f0340a41100f0981f41780e032250218a401a0a02b84705c0304506b07202c2581704e1080505a0660240b01f0700209705600e0543b01e00c10402837028010620030da00809801,
    0x7819c1887c0560480e0591181800884009a0a80d8230760404488117a0681a80f0441601f80e1420641786901a1ec108ec0500300c06c05c02c6b82002e2c0050271640243e8160960209588500e4bc0a82600c078028940580103200304a00827001,
    0x131201181b8610820481881c09c2b80886e2542342281b0540402007f0b20c00d00f0aa2281100e0d42f00c84401a0fc1783a042030240180a002c5683405c05c050890fc0241395b02c0203101f00e0b41981500c1080281e0700100a00305800834001,
    0x1601304a2ac448650e404837837038090088410781e03404a0360402702306c2002280f12a0c03200e0442a01481901a164550670aa0301084403002c1408d0fe5200502005c0245e85013c0202186600e07c1c92100c0b4028331a80107b8031180081c001,
    0x1983681303a0b0128e40640483c84b0b60700882406e0ac1889414a0401e0651a208c1500f0340d85e80e09c0c01106801a0a41d87826c0305108604202c178ab0ba0a0050170aa0243e8ba05c0200b0ad00e2544f81f00c0540285c0720109300302800850801,
    0x29e0cc260130ee0744e86304a0481c0cd064108088c71e00902f8850560400d87309e14c5680f0780683100e0f22701b0f301a0648d05e0520302284007602c0c0840ac5680507e02e0242482009a0201f81600e1e01a02700c07c028b912c010430030dc0081c801,
    0x5505a098540132300cc0e8af1180481282c1fc19c0881c0641601e8240840403181b1061dc1880f16a08c0d00e0541981e0a701a1180c8360e0030958291d802c250180423a80503509c024178281340202d09f00e1b0a783a00c0fc028150e4010490032660080a001,
    0x2681e1441b06f0130c23e46401d0720482a83e04a2c00888703827c3a915064040590810361801580f1f81601880e0dc46c3882a01a18c258190440304c84106c02c14853030198050571620240b84a06a0201402000e0582707300c1a40285e02a0103f80306800853801,
    0x501a07003c2a0248130880981684d03a0484d88815e0cc0887f162070288431dc0405002406406c3780f1960ac1e80e03408c1889501a1ac15060032030110e80b802c1e04b0f0060050f80420242781711e0202989c00e0800b05700c198028771280103d00304e00836801,
    0x5c050350b31e00781a01314823c1f8260a4048248440da2700885e04a0cc0e0690580408f83e1420900d80f0641d81c00e0560684702301a2201887c08e030a508504402c320820e4150051150520241089802e0203a96500e118b981600c44c028630760100a8030e200822801,
    0x9b0ce0504982e2041140f0132561b81a05f1540480e84e05a2bc088840cc5801281c0e80406902c0c41346180f0bc0f84d00e06410c0d02b01a08c2888c1120300c85505402c1104c0841d8050180d80245b8290420201e03600e1903788800c0800282810a010178031160081d801,
    0x1a81f1a40501d8270f2170170130e42443588808a0481a01d1422080882d0ea15c1f90c038040370cf13c0cc1600f0360903500e15a2a02681a01a204158230700306a81911402c1882a04438c050370300242a84208e0200b85900e0c04d18600c0580282010c0101400302a00817801,
    0x2542e82f03e0501a85409609c2301303c0b82c0920c80484304f03a09808845074128168530f20401292007e2fc3380f0ae06c6d80e0880e42487501a3282906e0640305984d03202c3304331c120050ab0c40241e96f06e0202881700e0a42106d00c0c0028690ca0101e00319200830801,
    0x501d0608ef0da050178592681041a8130c20782e89b05c0487e08d0f4074088261461601a06c09e0400e08004a1285680f16414c0d80e0580904309201a0681c8440e40302482305602c2f83e0a42bc050ec0440240c0940dc0205888200e0dc109c400c168028160a20109300308e0080a801,
    0x420b4144140471a80500f8941f80bc2a8130f009c0f0411380482c82e0da0ec088cf08c0982e8541700401a01c05a2581280f0b01147500e0f41288882401a0cc0d05314c030558390ec02c0c82b0641bc05095160024110180540201885f00e05c4609200c1200282902c010528031da0085c801,
    0xa8301742ac3c8f80500501b01f18223c1e01305e1982601e0c40481a9490aa1040881d15a4d81d82623e0404b8460382f81a00f04a1502e80e0361f86c88b01a0901601a2e20301f8811a402c5601907214c050600640244b16e0300202482a00e15c0b87600c310028800860101480307a0087e001,
    0xdc0a83d09a478180760de0501406703e4a81b01316236c2b02f03c048690511ba1e40889e03a0b84c0410dc0402a83b0a00707280f2142ac1280e09606c5d0bf01a318830240340302e8450d202c9484f03208c050972a40243f0940640201105300e1701501700c0e00286c0420100b0030ae00877001,
    0x521800a8200d00dc2185707a050f707305007c568130f416c1b0841440481782707819c0889f08e0741a92105c040260260e41040e00f0762408d00e04a0b40d88301a118350400960303a85905802c3f8980e2064050231180241f8650560200c06900e1606908200c0a80284420a010108033a600824801,
    0x6d07c2540a878040124270b60b8050861510600f40f81311015c3407e0900480f0d715609c088420b60f00e88e1020401a82e0c60982b00f0de1442600e14a0ec1281b01a3741a2281440300d02408c02c1d02c096264050790dc0242c89020a0205381800e2901103900c05c0287f0540104480302c00818801,
    0x6908d0621f00a844052080f50ea1a80503f8530920dc2701305033c1e85c2a60487d01e1181800882705e1c02901d0d00401e0851a21b01700f0383942380e23e1cc2f8a601a1041d82d1460301a01a0d602c4e85a12e1d8050190aa0243e823096020390a800e1981591b00c164028b00640103c80311400810801,
    0x844d0a00a821c0a83109e1b8100802260501f05d1988ac5401303e0dc140490a60482703d03c1a40889312009c1b02f03a0402416409a15c6b80f0e80701a80e2021c0340a701a06c128b70d80301683b03402c1a02413c2480514e032024678670740202306b00e0602a8be00c0ac0281714c011688030640080b001,
    0x640a81085e0f43b40a8811581d8188200520501c10f09e22c3e81315207c350b90500482e88712e0780888007a14c2182716c0401795d0e22ac8f80f1141200e00e05c1081a85701a1800d8a504a030320b308e02c7b09f076090050c717a0242606c0580202f82300e0e80c04000c0cc0287302e0104a80309600835801,
    0x1613e140740211a21540a83f08a42c3f0c20400501486f17a3301c0130941640f89b07c048140810600dc0889e0e45c06a8f60d40400e8580860bc1b00f0c24405e00e0ca0983c82e01a0f01a81b09a0301289d1d602c0d06d05a180050241060240c84115c0203f82c00e08c2601800c144028931500101100308c0087c801,
    0x2b0160fe1188e0700420a80a86c10c1401c86307e050228930521ec4481312c2701c01f1900483584a0500f80881e09e0dc3110020c0405c01d0f42201e80f05e3cc1b00e0381602702601a308171170360301a84804a02c5d01a09a9300502d0f2024290190e20201a09100e1041602300c1f0029a20c80100b80304400815801,
    0xe8158161842f42005b0a20840a82a2be0c84a06818e0501005f3180fc1481308a1b04e85503e0481c13311a218088bc03c6f41807b0bc040c807303a09c7180f1d81bc3100e0fc0701b04901a098428a814a030270580a602c1283c0342ec050420c2024168240320203287d00e3501a03b00c0600284128a0103c8030e200811001,
    0x444203e8160560cc4a8693681800a8400e20a83a89b064050320200ac2c01c8130523c81887c096048228cf1fe24408903050078628632220403f83e1140748580f16419c4d00e09e1500e05901a1ec1b0260ee0300d8cc05c02c4488204a0680507e0780242e8b412c0205888500e1d8350c900c2ac02823058010b880302e008ab001,
    0x613f6088208160a42581585c0660e80a8211383ac4082a080050cc0320402ac570130a22881485b1720480f83f24c37c0884b08a1400f08b3060404d8fe0601540e80f07c09c5d80e0941104f01c01a0bc3c08309e0301b01b12802c4502e086124050f90d60241a8732520200c82400e5742984200c174028181120101a00309a00849801,
    0x2e9150765381101626a6584d0410562080a8330420e869090326050390650dc08019013098298548af0520481c81f0621a40888807e16c2b01e0500401c0e70da1403a80f2342d05880e0be0dc2a89201a168a684405e0309582603602c1b06c09e1d00501a04a024218590920201a81900e0901e02d00c37c02939030010538031aa0080b801,
    0x26c160340fe14c780160763584897a0ba1340a88a082084198941420504302a0a4184100131600c82005c1040481484c03e1c80883125e30c4809d03c040140851cc24c1c00f03a12c1800e10209c3209601a0701f18d15e0303a82f2a802c2505a1c63080503d0340241286309e020d009200e1b01a82400c1640283c0ce010b88030f000827001,
    0x2e1c07307c0581081a0160441204a88707614c0a9030561601089809a0502e88308e0a8ba0130de3a86a0bf0640485e04005207c088571ea170188942520408f86505044c1f80f0a20741c00e0f40c02282701a16c0e0691e0030b683e17602c0d82618c24c050440aa0241b0fb04a0203a93900e064658b500c090028631320100c0030780087b001,
    0xf502e1503198617636c160160b20882108f0d81380a84807619c158210e80505489c066188208130400e82386b0ba0484a832298198089530802f4378df1300400f0610ae1301400f15626c0e80e1222281c06501a09c4301c08a0303704b0c002c4101b07c098050f10d20240d08922c0201282e00e0f40c88500c17c028245fa0101a80305a0083a801,
    0x2f85a02e08c2791d078214248160581501108106818c0a8420f21644605e0420504e90837a1b0aa8132140806084112c0482685808e1f00881f0524402e9b00d60407d01e0621981c80f0502489000e098118308c301a1701c0270380312287b0a202c228650360dc0502605e0242b01a0dc020390a800e1d81701900c1a40284a2220102a8030300081a801,
    0x2883b02d02e674118640f410c9b01607813c160220923400a83416e15038932084050159430765382c81320e1781002a0f20487211a0820e80888c03e0c8148700b00408006203c5982000f0ba2001400e03a1ac7090401a198500461880301809914602c3785c0e606c0509c08a0247182f0340201f06500e46c1285600c0b80285b13e0103700320200825001,
    0x7a16c6b8c402e0b41a8230dc4006a0160aa2f8218690441d80a89809e1681a07e0f4050108820561086c8130763f47b0200d0048270591ac5dc0885e37207c3a8850520403e88108e0785880f1fe1601880e0500741c8f301a2202e8ec0a40300e02729e02c1c07c14e198050571dc0245e0260c2020178b900e3906903e00c0640288705c0101b0030ac0080c001,
    0x9d14e1cc6109602e68c3282d0460d42d81615a22c8a8a01320880a8430781b8b60a339c05039021092190158130be298210e40400487e02a0662180884824a1380f8910b2040148324101780f00f13614c2380e11a0c40e8a501a6701c87d0d80307a01c15002c8c0700603380501b180024810ba0e80200d06b00e0bcb809a00c2000285c07c010750031900081b001,
    0xc02406c324fe07c02e2007307807a08c3781606a3385207316e1280a85b058180988e30780503b90004221c658130561ec24883364048bb0420760a8088331ec1508201f11c0405189c0520e81900f0f41643680e0d018cb081d01a14c268981c40301c89f03802c7f8270ea4a0050300360241c10807e0202e81a00e1c1240a500c0dc0281904a010228030d600817001,
    0x1140c03e0482505103602e144258740b82e01181607a2c82203512025c0a8220ac2781604a43a0506fa0f078084350132887b4158d40aa048100ae09213c0882a0761fc1986e03e0408b8640be1501480f03c0c8c680e0822a83b12a01a248140311ac0302386d0c602c1c89513809c05086114024180b60b00201c0bf00e098a184600c19c0282f032010128030f200844801,
    0x14619c0c06c05c0902283e02e2441b0570f21c03e8160960b44488107a1700a8440441d0c9894058050990cd0ac128108130784e81a07c05604883820118180088730aa0a8248b5076040690a82c624d1f80f0520784d00e0640e82f86901a074270870500301888312c02c0e05908e1d80502709a0240d85e0d00209589200e0681c02600c160028ce1c20101780304a00826001,
    0x7a06e1c40c0520984741209902e2e85a03e0c40d8500160468385e82d2282700a85107a08838079088050160ce0cc544308130a0214d884a078048158430403080894b1722502d82a1520400f8600662b02100f1001cc0f00e1182109783201a0e80e848206030140770be02c7001c35e5d80507f1e80241c81b0800204384d00e14c0d10e00c098028960d00100c80343400812801,
    0x128631341d80c0370da1605082402e2ac260f212c2f83881606c08c4e87e0ba0b40a86736a2481105706a050288e5058110450130423a84a85c28a0483c85005608008917086300630911460409201f1122606a00f07637c2480e052180278a601a27c1901d308030fc07305002c890410381500508409c0242f8270360201c86900e1006b01a00c164028260e40101c00320c00875801,
    0x2a42982505e2cc0c0721582f01b95102e18c170c81261604f016098148118361fa1140a82d15e3b8458221500505903507a63c1601316a0842206c19a0484e90b0ea4500883407836c2804a0e00403082a03e1e43580f12a29c1980e03c3dc1487401a2704099f03a0305b8600ca02c1406f130070050310820243c07c0b4020d684e00e2501c8e200c470028641a8010b20030320081c001,
    0x1744741c08004a4a00c0590dc14c1f88402e090d509b05c1187e0160e42c0960232b81600a83e0a40b4228ef0440506a0b315824c1a81305823c108a5096048310440a219c088200563c41a06c0780407b0a812c07c2180f164400b980e0ac0784309201a4383595d0f2030248f306402c3e8cd0500e80518b2b60241886514e0200d82700e244351d800c0680288d2240106c00308e0082f801,
    0x4010a11caf0d01120940c05f05e334268b102e3a41205906e260170160dc28c2313c0462d00a8880bc0d93d82d098050568451b02404d8130f60d41602107a048ea8761864880885d040288158510c40404993507823c0f80f1582cc4f00e0a02940f07e01a268148bc0760300eab40cc02c210320922840501c10c0242d84f0aa0204e81b00e09c2084800c460028991c80101c8030600080c801,
    0xae0650fa2bc2704013a1680c0ce0705681788102e3a88082409a2141f81605c1cc3205344c08c0a8461761a4b189c06c0501103e26e1782601308a16029063042048390cd07a250088c71ec0804607b0560403f89f0681d82880f0780a83100e1dc5643881e01a1288d0330520303d01d07602c548c30ac4d805042038024248661580205b07000e6c02782700c2080281a12c0103c8031780081c801,
    0x641303025033c9b8820c02b00c02509c1942a03802e1686607d0487c0450160de44c1712c3ee17c0a8813122bc2985908c050398222ba254558130d25b86a1950980481603511a1480888007a18c101681fe040158721761a02200f03e37c9480e0781443d85701a2303f8760c40301484a03a02c280710762d0050c70b80241406c0840204b8ca00e06c3083100c09c0287e0340104580308200835801,
    0x9e064ba0260aa0c01c87e1a01c00c0c704a22c6c84002e1801793608e090d50160f21684f17905c0dc0a82309a3c4350a50de0502f9890440b41b01316c36c3203e142048108730581e0088691dc5d49f02007a040448f30565908f80f21407c1a00e0960a8998bf01a078d498c0a20302e85705202c2189814e128051020760240e0940500208d12a00e1080d98800c0e802827208010970030c200860801,
    0x9415c064360eb04c104278301460e40c0551540945895702e26c4f84005e0e01201609c11c3010c0a824c0a88b0461681f933226050268821440883a0131d40d82305f0a6048548211342c0088d90c80d4450450400407208107a5381580f0bc1600f80e0dc0d03e02a01a18c0f0ec0780304c8951f202c0e8510661c8050431980245e01c0760201403200e2c8b381b00c280028760ce0100d00309200853801,
    0x708840920642b0761f80986f2000e20c00c0a00721b01284802e45c2a89421616c178160702d4970831cc7380aaf905c08c868371dc0501f89b5201681101309a0b44b88f06c048658460427300883e0582f88285906a0407810008a3e02600f0563945b80e13c3f4290c401a0a84b01e222030b489207802c8f81d0521f0050331940242892f0380203405700e1281908000c3bc028500da0103100306200852001,
    0x1081d100100064a60cd13a124130991fa1580c0302681045402502e578278ea090570ab016048154578381ce16c0a86663e3901184709c0501b8941643841f8130c01c07f82d1a4048268360fc084088bf08c3f01603e1700401003513e17c3c80f0e81141580e03e2ec8810601a3208e02a03c030670f61dc02c220ad03a2f8050dd48e024198780dc0210f89600e10c1409200c06c0284a3020105280303400828001,
    0x2b05981887c0d0064658851a24bc6a0260e44a00c1150da0c04488002e1041ca3c17419cb981609e0901788d1321d80a8400aa6ac8682305c0503f8a808e0dc270130444201f8c01a6048e11670f41800889809a1683a883058040e90205303a81a80f16414c5e00e05607c2285901a390260c90f20301a09b0de02c320820a4074050440520243e85e0960200e06900e4608f87300c298028630640107e00311400847001,
    0x7304e39c2506e0620642b8d20741082e85004c2280c0de11c1f05d83002e0947b8620e40e449016222170120b405e3b00a86717c0e104040046050170552481843b01306e0883608409c0481f82d2121fc088210a80d8968ee3e0040161fc0401682300f1480d44600e3441940f88301a3409784507a0300f02a09802c698fb1e01a8050d6246024148520780206c81c00e1602588200c26c0281b15c010348030760080d001,
    0x1d9ed26809c958690a20641884a2b618c5183a12e0980c09f2161402e87802e0c0128b5092204d1816072104450240c42fc0a9e80e4170368480700505104005c19c4f013176200110371120482393c18a0b4088760421b05499206c0407d0540580804a80f09a5b84c80e06a1686081f01a7c868afd0f40306a01e07a02c730e00682a00501d0be0247e0b3052020d989000e1102903300c3e402874036010e38032e600819001,
    0x68190871280ec1385e166064928a00623a4288e30941a40c0af104108319f802e670860251801b82e81614e124430390481040a93705e27cad12210205011838090170170130e41b46b02211c0481b8671be1540882d2880841f86109c040c183613c2241000f0d842c2a00e15a40c2683501a348158840c00306a87f03c02c4882a07a1140503403a0243d1fa0980201485900e0705618600c48c028832d6010140030fc00825801,
    0xa4068628fb0643b4350270760642187e1583901885e0de1d00c0260a20e86089402e1086586904a0c08681637a140968821a20900a8730dc1041799616c0511b8230d01e01c01305c12031040044048730811460dc0887c0da0b4108cd08e0401f95d1a02b81b00f05816c5500e2404e87e08001a07c1a83e056030448f914402c4f1881d00a8050bf07a0241a0843ca0203588d00e4380e06500c1c0028590780100d8030500084e801,
    0x440e00682f8ff20e1e81909104e064a403b184410218e80622ec0c06404c3304185e02e1f82506f202094798162741e4628874c21a40a8500c60e44a04905e0502e8a40466a8410130fa0e0170a01b6048240401965a40886206e17043021252040558af12611c1f80f0400d81600e09c1dc990a301a16c0f90d2100301583e0a802c0f2391c0ad40502a0e20240e8aa07a0203004500e53c1481c00c298028a2098010bd00306600814001,
    0x1409228a068358441ae1644d1000640642f8700a42d41d8dd36a2340c0e92340985885802e2443503a0c859c128160a20c0930bf13220c0a82413a1d0460c20720501786909208c770132b033c2e8cc05c048110dc1c4250088402b82082b037042040520a80c4170b000f28c0801f80e05823c2a9db01a4942701f0e40306c07c05602c3081e12e26c0504609a0244501d14e0205188500e198470f800c168028601a80105900303600826001,
    0x1808f0282180684f8f02ac338c28440f6064138bd0b23b4328e725e0ec0c04b062258130b902e3004d15c2364381d016254278468300941080a85e0482f0618913660507783905e1bc118130ae1045c13a1320481702218c2740896614a2fc508400900401b82d1ee1582780f1684a41000e0fa1701603601a4c0be0ac03e0308910209c02c1583503c1b40503e0e40249582a03a0202687700eaec4983400c070028c112e0104d8030d8008a1001,
    0x20a420cf1810500686286c07814c261f20e2064a50270641d8690801902ac0c0590761ec1882602e45c2193016c5984481604a0e86589240c0c00a88412c0903a8f30a20503205e1e02b8178131a22204f0c0144048248570442440897c2461d04a863222040108400f20b45880f11866c6b80e09e3e04e88701a3c81b07308e030310e018c02c3e882056078050942b00247303e17602085a3c00e118b98c900c15002985052010b88030ee0080d801,
    0x7217e22c229231f0068700330ee2044783c0b40643304c04e180190442925b80c0712842dc9b03b02e1d82c89719812c218160ca0942f88e0744a80a8301742ac121d60b0050250a7182348288130460e43a85e0d4048740961aa088088492660e02b8cb11a040590212823385500f06e1a42400e0401f8418db01a1e4160562e20300f9071c202c5a86e132170050621620249b85509c0200e82a00e3284109000c3340281c4460101480307a0088f001,
    0xd85b1621505e0670c2068140a51a80cc390941700641e0e719409c8385a06414c0c0443b41806b86c02e098188b41a056838816148164128a00a41d80a83a1140c02f8241ea0504b87b16e1088c81311c08c178700720489f0be1ac3300885e05c104350b30700403d09204215cc180f1b20b44b00e1900803784801a18c2e8690580319201f06c02c1f87e13c20c0501e056024758a606a0203701d00e0a82703e00c5b802887038010eb8030520083e801,
    0x1180d8a61180f4a984d10e0682d8281721f4228330c2064368e82800f0139341201c80c14718e1302d04402e250131180620ec3e0161301b0e70251bc4080a84b0b21c41d0300480507e0ff1ec1d82f8130d61081189305e0482c0390f647c0882238a25c170c23b0040dd03827e0850480f0d493c3a80e0ae34c1004001a6804f9f4090030160fb03e02c2e83615e1a40515803c024158471d80204d03500e1f8cc02a00c1700283e09c0103400320600814801,
    0x525400d8830d0119330cf07a0689c0730503c84f0ef2b60642290c1183a45502707819c0c16a0641e06908202e65c260260e414c188160762404e9e104a1800a9030ee5b82186c096050430590a43c4568130e24585e0231d6048178651a212808a3c0441609696505c041080801141041080f1481c02480e1580b43202001a0dc350401760303a89b05802c3f8f30f43080508441c0241f863056020df86900e0741a8c900c0a802b2512c0100e00320800827001,
    0x1370e80a40d84e0683402a92d1100683103d0f20a0370f03d8064648331662682285404e4e40c03c23a514192dc02e380338cc04c54c368160621e11383b0b40940a87226c2b8aa8993a00501203007412c480130ee1b0290f80460485c96d05e108088712180882518c0ca040170b10b01d82880f19c0e09980e2522705e02d01a2003d85006e0306c04039402c0f8c30d4498050ee2740240f08e1580201594d00e1e80e89b00c0d40282a17601091803364008de801,
    0xaa8c30de0f80d8842d226c1a1bb09c0696185c0aa118140bf1dc064311211f40cc268880dc09c0c08d12c1501e05b02e1cc930ab14e098680160c2458188440982bc0a9300da14c9585a0fa0504a8241b40c0218131a61802586616c048ff0cc0a41640886c0ee108110900720406b04a05c7542f80f042194d480e0701043591501a08050939092030690372c602c7a81f0584bc050700c8024b901e06c0203510f00e24c1f81d00c31c029d106a010238030380082b001,
    0x348b785d1264f00d82907c760c2188068068348bc1ea1384b8281700642a9cd1be3ec3a0331362a00c04d1864d02286802e0f0190540f2468130161ca45cac08d06220c0a8250c20ecb60a30ce050630530484502d0131223781d1242a60481184b10e180088d005e208290220b2040720391921b01700f094084c680e4302642f83801a1041002d1d4030828860d602c1b8ed03e1d80504033a0248105e03c0209583600e1901591b00c200029e80d4010f680311400827801,
    0x6a81ec3508008e3a80d8850523742e83e0ac0681a0631ac2707b1b70500642706907a1183f8c40aa0cc0c0271fe5fc4488402e1d0229670645105e0160d01505c09b0dc16c0a8a804a370b0044076050260730c2090bc0132080c08389f12c048218230da3f8088bf096494179a50440403e8e50a41081c80f05c36c1080e1d01284a86c01a2bc1c0200ee0302f92a0a202c8f8650e207c05109058024358401f4020431ca00e1d81b05e00c074028571640101f8031a60080e001,
    0x13206a494321741544dc0d87008e0a4a906a15c0681f21f0681742b0c522e064d88631421d46083d23e1180c03304e4bc2a93902e5504987f24e1341901604c2b4311f70e82100a8540620944b9310b60503703b2d0290120130f24144d8300c2048398530462a0088ac0b420d6808d05e040368ce1682c04b00f2660e41700e2841e02c87201a28c2516c0400304382d11802c5395c156360050ca06e024160490ca0200f04000e2bc6105000c0d8029673c6010240031d00081f801,
    0xe02a07e1781a8571942040d87625c240148b308e0682788b2660f81a14c0d4064140a60ac1ec550be13a2000c06309c09c5b08502e7006f0980aa1a4450160640981e1280f43c40a8f40fe29412893314050e48741ee3301d8131124305e8b9098048588cf12e08c0883a0c214c219002e00401105a1ac26c2580f228248e280e0421091b08d01a180561591960310084a07002c3909f0fa1040501f248024828370580202f81e00e4d8a784000c1940281d0560103880327600835801,
    0x1dc0e0f00541203883f06a1ac0d87c0bc15ca0829222068950ab08e69c3204f0680646e02810c240bd8702161a80c05d1440f41383302e119158631b03084001614c484130751540f00a84d22635037825062050570b60f4394310130480eca28441a00482d830126130088fe53e2101d0891ae0402182205e48c5480f0f28202d00e0ce0841703901a1085a8e454e030100a413602c4902d09487c0508d03e024620fa218020160c000e1f4288bc00c1240284003a0101580310e00832801,
    0x1b43900e0a812c0a8a50651581200d8820ee2445c115052068358572242c04d07c08e0641a03e0503a83210c2841d80c08114e4010982702e0cc2e8ce1e01182701617622c8d0260641ec0a9f60782bc2288004a0501886935c5688f8130de0904e96a076048310440f40c0088232b816c260cd0d0040e90ec0444201780f0dc14d8c00e0c2270108a501a1681c8c90f2030960202a402c6287e0a40b4051430da0245685923c0205888300e078b809200c7a40288d0a2010248030560081b001,
    0x12a06c3040e0580f017c152190d83780d8b506a0fc740651f00688b1632b8258f70771040642f06b0680a01f08c34013c0c07c1dc4c4320b802e4289f0330ec50c2b016102118a684e04c4980a8e710c29cef83c25c050228ab062134918130b830c1220e0d20485d83b1446fc088300462143110020c040dd84c0740885300f05e1a02180e0e82606502101a308171170c20311d94c04002c498f917c2240502d0f20240f8fc14a020250d400e1040f0e200c54c02c551b60100e80311000815801,
    0x158a52c01000e0cd1b07444b82a2701600d9280be3a41a85007e0681489234c2343e865228064628ef1488a01405708e0f80c0b50d62082788702e09d0c9641ae0cc1e81653027c9fab60ac0980a8760645104d0f80d4050128c412a300188130aa59826824248048bc05c1dc1ec0888b13c08c6b0440ea040658dd0de6481100f09831c1780e144250218e001a23c340af05c0304507407202c258a60c21080505a4ca0245501f0700209706700e5207801e00c104028371a2010df0030da0085b001,
    0x1643002b11224c0e06d06c284248510541980d89c2ec38c6105806a068768290a0120390881e00643616f24c8a8c70280683340c09207c15c5012302e26c1384f15a1ac388161480f4410b127621c0a8961f21181907c3280505e8251d80f03b0130621a8228700480482a84d134330088de40c0ec1183010c0407a8441a61ec3480f1782401d00e05e1303109e01a08421962442030170ab2a202c100390f44700504b1440243a02d03e0202d03800e30c5789d00c2dc028e70940101b80303a00890801,
    0x44219ca299d0563e00e0591ac1801b0400f20a80d8fb0a2374448b367e0681a87e0521601f8ce1420642f8e0208270d79960502b80c06c2b61e08383e02e3089f8271648743e81609e0cccc08d07a4bc0a8260e2280ef89b0640503208204a524270130789e41887c12c048228f31181d8088c909a1c0608230760407b08117a170b680f04436c4d00e1580e81786901a1ec108ec146030218cc05c02c6b8201902c00524b2b80244f0b40960209588500e5201c10200c078028940580103f8030a400885801,
    0x370821285a0bc2b00ac0e09411e19c450d306c1640d8a20c03c8249fb2be0689707906a0a4f38e1130064828581121202807e3220a00c0c70684ac598aa02e2fc1f0a104e349130160f015c9283332613c0a83d04c25c3e8a52f00501906b3ea0943881316c2e82b03c062048120be104174088ea3f821c7b87c0460402a8300ec258ac80f2140889500e0b82c49d0fa01a4910d8211e00304f84c0d202c171920401ec050950b6024378d03a20200f82d00e108960db00c0e0029062d2010160030b40080e801,
    0x560901a80dc308414541280e0fd1a01d03712a31449c0d82a2481003f85914e068248601142d0149a41780650b87307e3103699720c1200c0503f24601a0cf02e2604487e26809cad81608e24cdb2070e40cc0a85724c0981e878154050508c3064220128131ac1183e94e0d60481882409c2b8088a5328234228920ba0408a10e2220c01d80f0aa6581100e0d43805484401a1c01783a042030460f414802c5697b05c080051ab23e024b0b570720203101f00e0b4431bb00c1080281e0700108c80305800834001,
    0x748d24b16227c688370d02680e02b30e1286685216a4f80d8b90541e8a586e080068428bd5661642482906a0643005113c6f8aa83f20e5400c02814e1207d05802e1985c12d1686841381607c288660f308e3000a83311276c1315260c0503604f54c24c190130bc2983c0af1bc048418e50480f0088881de1382b09c1660401190c2121dc6180f22a0ecd980e11a5642a89201a6704104405e0301d06333c02c2e0701fe26c0505416c024218a92460206103900e2443482d00c3b8028ca03c010cb8031aa00816001,
    0x58074ba0ce1744e8a51820de0dc0e196056104432290d01280dad10a40a81b08020a0684a8401aa22c930a80520641a8591a219cef8850a21800c0b90504203f95102e1201a16517a1404f0160da1989703e0f25240a93608e0cc6a0261ee050c996707a37c5c01304a2ac448650e40484e85e1e0090088c00781e0868c4296040270230ac2982280f2320c03200e0445902e8cf01a270552230aa0301084412e02c9a88d5225200502005c0246587c55e0202188700e07c1c92100c0b40289b1ac011328031180081c001,
    0xde0700745705b096188299621364ec0e0372000acac1ab0821bc0d9030ea1281505a06c068c18611744182013519c064d008006a554249241f81640c0741c80a09910f02e3acb80a8068120a681604eb68280583483800a8a32a41986883304c0504507911e264a101318209419285108049240c914e3ec088650621182f03c1120406c0a20463505580f0f02382280e4540888d03b01a3dc320ed32c0303882105e02c2a844074854050af0400241709c2c00207d06300e25c0f84c00c0e40282d0ec0100f003244008a7001,
    0x8a07012e0741604236a248a3ac609616c0e0530c40dc15a1a1762940d8411a67c87d02a1180681b22d20e1682907b0d0064149cd21a4d81a9c110c3940c12523e3b01405902e48828a2b17419c1a01615a09c4a89f1343080a8501d00f8f514e2f00503f8a808e198368130be890128e40640483c9431142d4088241ea4301889426a0401e0651a208c8900f0e43345e80e09c0c01115001a2c01d878384030510f104202c178ab0ba20c0503a0aa0243e8ea05c0203b93a00e6c49601f00c2980285c0720109300319000850801]

private def rowWitness (bits r : Nat) : Nat := (bits >>> (11 * r)) &&& 2047

private def goodRow (n : Nat) : Bool :=
  let bits := witnesses[n]?.getD 0
  let bound := 2 * lowerBound n - 2
  (List.range n).all fun r =>
    let k := rowWitness bits r
    decide (1 ≤ k ∧ k < 1110 ∧ k < bound ∧ squareCount k % n = r)

private def block (b : Nat) : Bool :=
  (List.range 16).all fun j => decide (16 * b + j > 150) || goodRow (16 * b + j)

private theorem ofBlock {n b : Nat} (h : block b = true) (hb : n / 16 = b) (hn : n ≤ 150) :
    goodRow n = true := by
  subst b
  have h' := List.all_eq_true.mp h (n % 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.div_add_mod] at h'
  simpa [Nat.not_lt.mpr hn] using h'

private theorem rowsChecked {n : Nat} (hn : n ≤ 150) : goodRow n = true := by
  have hb : n / 16 < 10 := by omega
  have he : ∀ b < 10, block b = true := by
    intro b h
    interval_cases b <;> decide +kernel
  exact ofBlock (he _ hb) rfl hn

end OMA.A237656Prefix

open OMA.A237656Prefix in
theorem OMA.solution : OMA.R_oeis_a237656_R1.H1 := by
  intro n _ hn r hr
  have hrow := rowsChecked hn
  have h := of_decide_eq_true (List.all_eq_true.mp hrow r (List.mem_range.mpr hr))
  let k := rowWitness (witnesses[n]?.getD 0) r
  change 1 ≤ k ∧ k < 1110 ∧ k < 2 * lowerBound n - 2 ∧ squareCount k % n = r at h
  obtain ⟨hpos, hsmall, hbound, hres⟩ := h
  have hprime := bound_correct hn
  exact ⟨k, hpos, by omega, (squareCount_correct hsmall) ▸ hres⟩
