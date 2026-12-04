import OMAReductions.R_oeis_a088104_R1

-- Step oeis-a088104.R1.H1: hypothesis H1 of reduction oeis-a088104.R1
-- Credit: @brennanmceachran
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime







-- The finite range of Amarnath Murthy's prime-prefix conjecture.
-- @JeremyDevs formalized the statement. @goldjoshua81-dev supplied the reduction and computed the range.
namespace OMA.S_oeis_a088104


private def expBits : List Bool → ℕ
  | [] => 0
  | b :: bs => expBits bs * 2 + if b then 1 else 0

private def powBits (n g : ℕ) : List Bool → ℕ
  | [] => 1
  | b :: bs => (((powBits n g bs)^2) * if b then g else 1) % n

private theorem powBits_cast (n g : ℕ) (bs : List Bool) :
    (powBits n g bs : ZMod n) = (g : ZMod n)^(expBits bs) := by
  induction bs with
  | nil => simp [powBits, expBits]
  | cons b bs ih =>
    cases b <;> simp [powBits, expBits, ZMod.natCast_mod, pow_add, pow_mul, ih]

private theorem powBits_cert (n g e r : ℕ) (bs : List Bool)
    (he : expBits bs = e) (hr : powBits n g bs = r) :
    (g : ZMod n)^e = (r : ℕ) := by
  rw [← he, ← hr, powBits_cast]



private theorem witnessPrime_1 : Nat.Prime 2 := Nat.prime_two


set_option maxRecDepth 4096 in
private theorem mod_2_1 : (2 : ZMod 37)^36 = 1 :=
  powBits_cert 37 2 36 1 ((List.range 6).map (Nat.testBit 36)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_2_2 : (2 : ZMod 37)^18 = 36 :=
  powBits_cert 37 2 18 36 ((List.range 5).map (Nat.testBit 18)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_2_3 : (2 : ZMod 37)^12 = 26 :=
  powBits_cert 37 2 12 26 ((List.range 4).map (Nat.testBit 12)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_2 : Nat.Prime 37 := by
  apply lucas_primality _ 2 mod_2_1
  intro q hq hd
  change q ∣ (2^2) * (3^2) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (2 : ZMod 37)^12 ≠ 1
    rw [mod_2_3]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (2 : ZMod 37)^18 ≠ 1
    rw [mod_2_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_3_1 : (5 : ZMod 577)^576 = 1 :=
  powBits_cert 577 5 576 1 ((List.range 10).map (Nat.testBit 576)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_3_2 : (5 : ZMod 577)^288 = 576 :=
  powBits_cert 577 5 288 576 ((List.range 9).map (Nat.testBit 288)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_3_3 : (5 : ZMod 577)^192 = 363 :=
  powBits_cert 577 5 192 363 ((List.range 8).map (Nat.testBit 192)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_3 : Nat.Prime 577 := by
  apply lucas_primality _ 5 mod_3_1
  intro q hq hd
  change q ∣ (2^6) * (3^2) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 577)^192 ≠ 1
    rw [mod_3_3]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 577)^288 ≠ 1
    rw [mod_3_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_4_1 : (17 : ZMod 7681)^7680 = 1 :=
  powBits_cert 7681 17 7680 1 ((List.range 13).map (Nat.testBit 7680)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_4_2 : (17 : ZMod 7681)^3840 = 7680 :=
  powBits_cert 7681 17 3840 7680 ((List.range 12).map (Nat.testBit 3840)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_4_3 : (17 : ZMod 7681)^2560 = 684 :=
  powBits_cert 7681 17 2560 684 ((List.range 12).map (Nat.testBit 2560)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_4_5 : (17 : ZMod 7681)^1536 = 5095 :=
  powBits_cert 7681 17 1536 5095 ((List.range 11).map (Nat.testBit 1536)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_4 : Nat.Prime 7681 := by
  apply lucas_primality _ 17 mod_4_1
  intro q hq hd
  change q ∣ (2^9) * (3^1) * (5^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (17 : ZMod 7681)^1536 ≠ 1
    rw [mod_4_5]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (17 : ZMod 7681)^2560 ≠ 1
      rw [mod_4_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (17 : ZMod 7681)^3840 ≠ 1
      rw [mod_4_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_5_1 : (3 : ZMod 11777)^11776 = 1 :=
  powBits_cert 11777 3 11776 1 ((List.range 14).map (Nat.testBit 11776)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_5_2 : (3 : ZMod 11777)^5888 = 11776 :=
  powBits_cert 11777 3 5888 11776 ((List.range 13).map (Nat.testBit 5888)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_5_23 : (3 : ZMod 11777)^512 = 6154 :=
  powBits_cert 11777 3 512 6154 ((List.range 10).map (Nat.testBit 512)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_5 : Nat.Prime 11777 := by
  apply lucas_primality _ 3 mod_5_1
  intro q hq hd
  change q ∣ (2^9) * (23^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 11777)^512 ≠ 1
    rw [mod_5_23]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 11777)^5888 ≠ 1
    rw [mod_5_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_6_1 : (3 : ZMod 133121)^133120 = 1 :=
  powBits_cert 133121 3 133120 1 ((List.range 18).map (Nat.testBit 133120)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_6_2 : (3 : ZMod 133121)^66560 = 133120 :=
  powBits_cert 133121 3 66560 133120 ((List.range 17).map (Nat.testBit 66560)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_6_5 : (3 : ZMod 133121)^26624 = 61662 :=
  powBits_cert 133121 3 26624 61662 ((List.range 15).map (Nat.testBit 26624)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_6_13 : (3 : ZMod 133121)^10240 = 97264 :=
  powBits_cert 133121 3 10240 97264 ((List.range 14).map (Nat.testBit 10240)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_6 : Nat.Prime 133121 := by
  apply lucas_primality _ 3 mod_6_1
  intro q hq hd
  change q ∣ (2^11) * (5^1) * (13^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 133121)^10240 ≠ 1
    rw [mod_6_13]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 133121)^26624 ≠ 1
      rw [mod_6_5]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 133121)^66560 ≠ 1
      rw [mod_6_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_7_1 : (5 : ZMod 1769473)^1769472 = 1 :=
  powBits_cert 1769473 5 1769472 1 ((List.range 21).map (Nat.testBit 1769472)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_7_2 : (5 : ZMod 1769473)^884736 = 1769472 :=
  powBits_cert 1769473 5 884736 1769472 ((List.range 20).map (Nat.testBit 884736)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_7_3 : (5 : ZMod 1769473)^589824 = 885888 :=
  powBits_cert 1769473 5 589824 885888 ((List.range 20).map (Nat.testBit 589824)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_7 : Nat.Prime 1769473 := by
  apply lucas_primality _ 5 mod_7_1
  intro q hq hd
  change q ∣ (2^16) * (3^3) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 1769473)^589824 ≠ 1
    rw [mod_7_3]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 1769473)^884736 ≠ 1
    rw [mod_7_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_8_1 : (3 : ZMod 19529729)^19529728 = 1 :=
  powBits_cert 19529729 3 19529728 1 ((List.range 25).map (Nat.testBit 19529728)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_8_2 : (3 : ZMod 19529729)^9764864 = 19529728 :=
  powBits_cert 19529729 3 9764864 19529728 ((List.range 24).map (Nat.testBit 9764864)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_8_149 : (3 : ZMod 19529729)^131072 = 3012427 :=
  powBits_cert 19529729 3 131072 3012427 ((List.range 18).map (Nat.testBit 131072)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_8 : Nat.Prime 19529729 := by
  apply lucas_primality _ 3 mod_8_1
  intro q hq hd
  change q ∣ (2^17) * (149^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 149 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 19529729)^131072 ≠ 1
    rw [mod_8_149]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 19529729)^9764864 ≠ 1
    rw [mod_8_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_9_1 : (6 : ZMod 230686721)^230686720 = 1 :=
  powBits_cert 230686721 6 230686720 1 ((List.range 28).map (Nat.testBit 230686720)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_9_2 : (6 : ZMod 230686721)^115343360 = 230686720 :=
  powBits_cert 230686721 6 115343360 230686720 ((List.range 27).map (Nat.testBit 115343360)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_9_5 : (6 : ZMod 230686721)^46137344 = 71292727 :=
  powBits_cert 230686721 6 46137344 71292727 ((List.range 26).map (Nat.testBit 46137344)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_9_11 : (6 : ZMod 230686721)^20971520 = 113881036 :=
  powBits_cert 230686721 6 20971520 113881036 ((List.range 25).map (Nat.testBit 20971520)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_9 : Nat.Prime 230686721 := by
  apply lucas_primality _ 6 mod_9_1
  intro q hq hd
  change q ∣ (2^22) * (5^1) * (11^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (6 : ZMod 230686721)^20971520 ≠ 1
    rw [mod_9_11]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (6 : ZMod 230686721)^46137344 ≠ 1
      rw [mod_9_5]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (6 : ZMod 230686721)^115343360 ≠ 1
      rw [mod_9_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_10_1 : (3 : ZMod 2910846977)^2910846976 = 1 :=
  powBits_cert 2910846977 3 2910846976 1 ((List.range 32).map (Nat.testBit 2910846976)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_10_2 : (3 : ZMod 2910846977)^1455423488 = 2910846976 :=
  powBits_cert 2910846977 3 1455423488 2910846976 ((List.range 31).map (Nat.testBit 1455423488)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_10_347 : (3 : ZMod 2910846977)^8388608 = 283372461 :=
  powBits_cert 2910846977 3 8388608 283372461 ((List.range 24).map (Nat.testBit 8388608)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_10 : Nat.Prime 2910846977 := by
  apply lucas_primality _ 3 mod_10_1
  intro q hq hd
  change q ∣ (2^23) * (347^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 347 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 2910846977)^8388608 ≠ 1
    rw [mod_10_347]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 2910846977)^1455423488 ≠ 1
    rw [mod_10_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_11_1 : (29 : ZMod 31004295169)^31004295168 = 1 :=
  powBits_cert 31004295169 29 31004295168 1 ((List.range 35).map (Nat.testBit 31004295168)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_11_2 : (29 : ZMod 31004295169)^15502147584 = 31004295168 :=
  powBits_cert 31004295169 29 15502147584 31004295168 ((List.range 34).map (Nat.testBit 15502147584)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_11_3 : (29 : ZMod 31004295169)^10334765056 = 8473074918 :=
  powBits_cert 31004295169 29 10334765056 8473074918 ((List.range 34).map (Nat.testBit 10334765056)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_11_7 : (29 : ZMod 31004295169)^4429185024 = 19418365364 :=
  powBits_cert 31004295169 29 4429185024 19418365364 ((List.range 33).map (Nat.testBit 4429185024)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_11_11 : (29 : ZMod 31004295169)^2818572288 = 23013937075 :=
  powBits_cert 31004295169 29 2818572288 23013937075 ((List.range 32).map (Nat.testBit 2818572288)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_11 : Nat.Prime 31004295169 := by
  apply lucas_primality _ 29 mod_11_1
  intro q hq hd
  change q ∣ (2^27) * (3^1) * (7^1) * (11^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (29 : ZMod 31004295169)^2818572288 ≠ 1
    rw [mod_11_11]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (29 : ZMod 31004295169)^4429185024 ≠ 1
      rw [mod_11_7]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (29 : ZMod 31004295169)^10334765056 ≠ 1
        rw [mod_11_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (29 : ZMod 31004295169)^15502147584 ≠ 1
        rw [mod_11_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_12_1 : (7 : ZMod 370440929281)^370440929280 = 1 :=
  powBits_cert 370440929281 7 370440929280 1 ((List.range 39).map (Nat.testBit 370440929280)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_12_2 : (7 : ZMod 370440929281)^185220464640 = 370440929280 :=
  powBits_cert 370440929281 7 185220464640 370440929280 ((List.range 38).map (Nat.testBit 185220464640)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_12_3 : (7 : ZMod 370440929281)^123480309760 = 167966997649 :=
  powBits_cert 370440929281 7 123480309760 167966997649 ((List.range 37).map (Nat.testBit 123480309760)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_12_5 : (7 : ZMod 370440929281)^74088185856 = 285320732891 :=
  powBits_cert 370440929281 7 74088185856 285320732891 ((List.range 37).map (Nat.testBit 74088185856)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_12_23 : (7 : ZMod 370440929281)^16106127360 = 58079618572 :=
  powBits_cert 370440929281 7 16106127360 58079618572 ((List.range 34).map (Nat.testBit 16106127360)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_12 : Nat.Prime 370440929281 := by
  apply lucas_primality _ 7 mod_12_1
  intro q hq hd
  change q ∣ (2^30) * (3^1) * (5^1) * (23^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 370440929281)^16106127360 ≠ 1
    rw [mod_12_23]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 370440929281)^74088185856 ≠ 1
      rw [mod_12_5]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 370440929281)^123480309760 ≠ 1
        rw [mod_12_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 370440929281)^185220464640 ≠ 1
        rw [mod_12_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_13_1 : (7 : ZMod 4123168604161)^4123168604160 = 1 :=
  powBits_cert 4123168604161 7 4123168604160 1 ((List.range 42).map (Nat.testBit 4123168604160)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_13_2 : (7 : ZMod 4123168604161)^2061584302080 = 4123168604160 :=
  powBits_cert 4123168604161 7 2061584302080 4123168604160 ((List.range 41).map (Nat.testBit 2061584302080)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_13_3 : (7 : ZMod 4123168604161)^1374389534720 = 1686758099335 :=
  powBits_cert 4123168604161 7 1374389534720 1686758099335 ((List.range 41).map (Nat.testBit 1374389534720)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_13_5 : (7 : ZMod 4123168604161)^824633720832 = 804777349532 :=
  powBits_cert 4123168604161 7 824633720832 804777349532 ((List.range 40).map (Nat.testBit 824633720832)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_13 : Nat.Prime 4123168604161 := by
  apply lucas_primality _ 7 mod_13_1
  intro q hq hd
  change q ∣ (2^38) * (3^1) * (5^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 4123168604161)^824633720832 ≠ 1
    rw [mod_13_5]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 4123168604161)^1374389534720 ≠ 1
      rw [mod_13_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 4123168604161)^2061584302080 ≠ 1
      rw [mod_13_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_14_1 : (7 : ZMod 43808666419201)^43808666419200 = 1 :=
  powBits_cert 43808666419201 7 43808666419200 1 ((List.range 46).map (Nat.testBit 43808666419200)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_14_2 : (7 : ZMod 43808666419201)^21904333209600 = 43808666419200 :=
  powBits_cert 43808666419201 7 21904333209600 43808666419200 ((List.range 45).map (Nat.testBit 21904333209600)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_14_3 : (7 : ZMod 43808666419201)^14602888806400 = 10971296345799 :=
  powBits_cert 43808666419201 7 14602888806400 10971296345799 ((List.range 44).map (Nat.testBit 14602888806400)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_14_5 : (7 : ZMod 43808666419201)^8761733283840 = 1592907124487 :=
  powBits_cert 43808666419201 7 8761733283840 1592907124487 ((List.range 43).map (Nat.testBit 8761733283840)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_14_17 : (7 : ZMod 43808666419201)^2576980377600 = 41353932867848 :=
  powBits_cert 43808666419201 7 2576980377600 41353932867848 ((List.range 42).map (Nat.testBit 2576980377600)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_14 : Nat.Prime 43808666419201 := by
  apply lucas_primality _ 7 mod_14_1
  intro q hq hd
  change q ∣ (2^35) * (3^1) * (5^2) * (17^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 43808666419201)^2576980377600 ≠ 1
    rw [mod_14_17]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 43808666419201)^8761733283840 ≠ 1
      rw [mod_14_5]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 43808666419201)^14602888806400 ≠ 1
        rw [mod_14_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 43808666419201)^21904333209600 ≠ 1
        rw [mod_14_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_15_1 : (5 : ZMod 474989023199233)^474989023199232 = 1 :=
  powBits_cert 474989023199233 5 474989023199232 1 ((List.range 49).map (Nat.testBit 474989023199232)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_15_2 : (5 : ZMod 474989023199233)^237494511599616 = 474989023199232 :=
  powBits_cert 474989023199233 5 237494511599616 474989023199232 ((List.range 48).map (Nat.testBit 237494511599616)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_15_3 : (5 : ZMod 474989023199233)^158329674399744 = 237494492725248 :=
  powBits_cert 474989023199233 5 158329674399744 237494492725248 ((List.range 48).map (Nat.testBit 158329674399744)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_15 : Nat.Prime 474989023199233 := by
  apply lucas_primality _ 5 mod_15_1
  intro q hq hd
  change q ∣ (2^44) * (3^3) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 474989023199233)^158329674399744 ≠ 1
    rw [mod_15_3]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 474989023199233)^237494511599616 ≠ 1
    rw [mod_15_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_16_1 : (5 : ZMod 5317238231924737)^5317238231924736 = 1 :=
  powBits_cert 5317238231924737 5 5317238231924736 1 ((List.range 53).map (Nat.testBit 5317238231924736)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_16_2 : (5 : ZMod 5317238231924737)^2658619115962368 = 5317238231924736 :=
  powBits_cert 5317238231924737 5 2658619115962368 5317238231924736 ((List.range 52).map (Nat.testBit 2658619115962368)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_16_3 : (5 : ZMod 5317238231924737)^1772412743974912 = 4821925740476850 :=
  powBits_cert 5317238231924737 5 1772412743974912 4821925740476850 ((List.range 51).map (Nat.testBit 1772412743974912)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_16_13 : (5 : ZMod 5317238231924737)^409018325532672 = 1802209827343415 :=
  powBits_cert 5317238231924737 5 409018325532672 1802209827343415 ((List.range 49).map (Nat.testBit 409018325532672)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_16_31 : (5 : ZMod 5317238231924737)^171523813933056 = 3378931598930531 :=
  powBits_cert 5317238231924737 5 171523813933056 3378931598930531 ((List.range 48).map (Nat.testBit 171523813933056)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_16 : Nat.Prime 5317238231924737 := by
  apply lucas_primality _ 5 mod_16_1
  intro q hq hd
  change q ∣ (2^42) * (3^1) * (13^1) * (31^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 5317238231924737)^171523813933056 ≠ 1
    rw [mod_16_31]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 5317238231924737)^409018325532672 ≠ 1
      rw [mod_16_13]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 5317238231924737)^1772412743974912 ≠ 1
        rw [mod_16_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 5317238231924737)^2658619115962368 ≠ 1
        rw [mod_16_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_17_1 : (17 : ZMod 59109745109237761)^59109745109237760 = 1 :=
  powBits_cert 59109745109237761 17 59109745109237760 1 ((List.range 56).map (Nat.testBit 59109745109237760)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_17_2 : (17 : ZMod 59109745109237761)^29554872554618880 = 59109745109237760 :=
  powBits_cert 59109745109237761 17 29554872554618880 59109745109237760 ((List.range 55).map (Nat.testBit 29554872554618880)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_17_3 : (17 : ZMod 59109745109237761)^19703248369745920 = 3347822176803081 :=
  powBits_cert 59109745109237761 17 19703248369745920 3347822176803081 ((List.range 55).map (Nat.testBit 19703248369745920)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_17_5 : (17 : ZMod 59109745109237761)^11821949021847552 = 17901859990141041 :=
  powBits_cert 59109745109237761 17 11821949021847552 17901859990141041 ((List.range 54).map (Nat.testBit 11821949021847552)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_17_7 : (17 : ZMod 59109745109237761)^8444249301319680 = 34243982706883030 :=
  powBits_cert 59109745109237761 17 8444249301319680 34243982706883030 ((List.range 53).map (Nat.testBit 8444249301319680)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_17 : Nat.Prime 59109745109237761 := by
  apply lucas_primality _ 17 mod_17_1
  intro q hq hd
  change q ∣ (2^49) * (3^1) * (5^1) * (7^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (17 : ZMod 59109745109237761)^8444249301319680 ≠ 1
    rw [mod_17_7]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (17 : ZMod 59109745109237761)^11821949021847552 ≠ 1
      rw [mod_17_5]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (17 : ZMod 59109745109237761)^19703248369745920 ≠ 1
        rw [mod_17_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (17 : ZMod 59109745109237761)^29554872554618880 ≠ 1
        rw [mod_17_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_18_1 : (5 : ZMod 619807898716864513)^619807898716864512 = 1 :=
  powBits_cert 619807898716864513 5 619807898716864512 1 ((List.range 60).map (Nat.testBit 619807898716864512)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_18_2 : (5 : ZMod 619807898716864513)^309903949358432256 = 619807898716864512 :=
  powBits_cert 619807898716864513 5 309903949358432256 619807898716864512 ((List.range 59).map (Nat.testBit 309903949358432256)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_18_3 : (5 : ZMod 619807898716864513)^206602632905621504 = 512624090134671462 :=
  powBits_cert 619807898716864513 5 206602632905621504 512624090134671462 ((List.range 58).map (Nat.testBit 206602632905621504)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_18_367 : (5 : ZMod 619807898716864513)^1688849860263936 = 460683610633413924 :=
  powBits_cert 619807898716864513 5 1688849860263936 460683610633413924 ((List.range 51).map (Nat.testBit 1688849860263936)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_18 : Nat.Prime 619807898716864513 := by
  apply lucas_primality _ 5 mod_18_1
  intro q hq hd
  change q ∣ (2^49) * (3^1) * (367^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 367 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 619807898716864513)^1688849860263936 ≠ 1
    rw [mod_18_367]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 619807898716864513)^206602632905621504 ≠ 1
      rw [mod_18_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 619807898716864513)^309903949358432256 ≠ 1
      rw [mod_18_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_19_1 : (5 : ZMod 6782421038819966977)^6782421038819966976 = 1 :=
  powBits_cert 6782421038819966977 5 6782421038819966976 1 ((List.range 63).map (Nat.testBit 6782421038819966976)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_19_2 : (5 : ZMod 6782421038819966977)^3391210519409983488 = 6782421038819966976 :=
  powBits_cert 6782421038819966977 5 3391210519409983488 6782421038819966976 ((List.range 62).map (Nat.testBit 3391210519409983488)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_19_3 : (5 : ZMod 6782421038819966977)^2260807012939988992 = 406126614501833955 :=
  powBits_cert 6782421038819966977 5 2260807012939988992 406126614501833955 ((List.range 61).map (Nat.testBit 2260807012939988992)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_19_251 : (5 : ZMod 6782421038819966977)^27021597764222976 = 6239679264604199403 :=
  powBits_cert 6782421038819966977 5 27021597764222976 6239679264604199403 ((List.range 55).map (Nat.testBit 27021597764222976)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_19 : Nat.Prime 6782421038819966977 := by
  apply lucas_primality _ 5 mod_19_1
  intro q hq hd
  change q ∣ (2^53) * (3^1) * (251^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 251 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 6782421038819966977)^27021597764222976 ≠ 1
    rw [mod_19_251]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 6782421038819966977)^2260807012939988992 ≠ 1
      rw [mod_19_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 6782421038819966977)^3391210519409983488 ≠ 1
      rw [mod_19_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_20_1 : (19 : ZMod 71012758924377980929)^71012758924377980928 = 1 :=
  powBits_cert 71012758924377980929 19 71012758924377980928 1 ((List.range 66).map (Nat.testBit 71012758924377980928)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_20_2 : (19 : ZMod 71012758924377980929)^35506379462188990464 = 71012758924377980928 :=
  powBits_cert 71012758924377980929 19 35506379462188990464 71012758924377980928 ((List.range 65).map (Nat.testBit 35506379462188990464)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_20_3 : (19 : ZMod 71012758924377980929)^23670919641459326976 = 39371779375958121361 :=
  powBits_cert 71012758924377980929 19 23670919641459326976 39371779375958121361 ((List.range 65).map (Nat.testBit 23670919641459326976)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_20_73 : (19 : ZMod 71012758924377980929)^972777519512027136 = 63037615750774177820 :=
  powBits_cert 71012758924377980929 19 972777519512027136 63037615750774177820 ((List.range 60).map (Nat.testBit 972777519512027136)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_20 : Nat.Prime 71012758924377980929 := by
  apply lucas_primality _ 19 mod_20_1
  intro q hq hd
  change q ∣ (2^55) * (3^3) * (73^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 73 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (19 : ZMod 71012758924377980929)^972777519512027136 ≠ 1
    rw [mod_20_73]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (19 : ZMod 71012758924377980929)^23670919641459326976 ≠ 1
      rw [mod_20_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (19 : ZMod 71012758924377980929)^35506379462188990464 ≠ 1
      rw [mod_20_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_21_1 : (3 : ZMod 731816925049196118017)^731816925049196118016 = 1 :=
  powBits_cert 731816925049196118017 3 731816925049196118016 1 ((List.range 70).map (Nat.testBit 731816925049196118016)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_21_2 : (3 : ZMod 731816925049196118017)^365908462524598059008 = 731816925049196118016 :=
  powBits_cert 731816925049196118017 3 365908462524598059008 731816925049196118016 ((List.range 69).map (Nat.testBit 365908462524598059008)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_21_2539 : (3 : ZMod 731816925049196118017)^288230376151711744 = 100451230493411012205 :=
  powBits_cert 731816925049196118017 3 288230376151711744 100451230493411012205 ((List.range 59).map (Nat.testBit 288230376151711744)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_21 : Nat.Prime 731816925049196118017 := by
  apply lucas_primality _ 3 mod_21_1
  intro q hq hd
  change q ∣ (2^58) * (2539^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 2539 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 731816925049196118017)^288230376151711744 ≠ 1
    rw [mod_21_2539]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 731816925049196118017)^365908462524598059008 ≠ 1
    rw [mod_21_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_22_1 : (7 : ZMod 7906735678593756561409)^7906735678593756561408 = 1 :=
  powBits_cert 7906735678593756561409 7 7906735678593756561408 1 ((List.range 73).map (Nat.testBit 7906735678593756561408)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_22_2 : (7 : ZMod 7906735678593756561409)^3953367839296878280704 = 7906735678593756561408 :=
  powBits_cert 7906735678593756561409 7 3953367839296878280704 7906735678593756561408 ((List.range 72).map (Nat.testBit 3953367839296878280704)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_22_3 : (7 : ZMod 7906735678593756561409)^2635578559531252187136 = 5121518342109949429657 :=
  powBits_cert 7906735678593756561409 7 2635578559531252187136 5121518342109949429657 ((List.range 72).map (Nat.testBit 2635578559531252187136)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_22_127 : (7 : ZMod 7906735678593756561409)^62257761248769736704 = 4690424394165242080143 :=
  powBits_cert 7906735678593756561409 7 62257761248769736704 4690424394165242080143 ((List.range 66).map (Nat.testBit 62257761248769736704)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_22 : Nat.Prime 7906735678593756561409 := by
  apply lucas_primality _ 7 mod_22_1
  intro q hq hd
  change q ∣ (2^61) * (3^3) * (127^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 127 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 7906735678593756561409)^62257761248769736704 ≠ 1
    rw [mod_22_127]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 7906735678593756561409)^2635578559531252187136 ≠ 1
      rw [mod_22_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 7906735678593756561409)^3953367839296878280704 ≠ 1
      rw [mod_22_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_23_1 : (3 : ZMod 83803558326862492991489)^83803558326862492991488 = 1 :=
  powBits_cert 83803558326862492991489 3 83803558326862492991488 1 ((List.range 77).map (Nat.testBit 83803558326862492991488)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_23_2 : (3 : ZMod 83803558326862492991489)^41901779163431246495744 = 83803558326862492991488 :=
  powBits_cert 83803558326862492991489 3 41901779163431246495744 83803558326862492991488 ((List.range 76).map (Nat.testBit 41901779163431246495744)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_23_7 : (3 : ZMod 83803558326862492991489)^11971936903837498998784 = 72416883693687391301372 :=
  powBits_cert 83803558326862492991489 3 11971936903837498998784 72416883693687391301372 ((List.range 74).map (Nat.testBit 11971936903837498998784)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_23_11 : (3 : ZMod 83803558326862492991489)^7618505302442044817408 = 23756163178272260794565 :=
  powBits_cert 83803558326862492991489 3 7618505302442044817408 23756163178272260794565 ((List.range 73).map (Nat.testBit 7618505302442044817408)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_23_59 : (3 : ZMod 83803558326862492991489)^1420399293675635474432 = 81172065108713222615317 :=
  powBits_cert 83803558326862492991489 3 1420399293675635474432 81172065108713222615317 ((List.range 71).map (Nat.testBit 1420399293675635474432)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_23 : Nat.Prime 83803558326862492991489 := by
  apply lucas_primality _ 3 mod_23_1
  intro q hq hd
  change q ∣ (2^64) * (7^1) * (11^1) * (59^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 83803558326862492991489)^1420399293675635474432 ≠ 1
    rw [mod_23_59]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 83803558326862492991489)^7618505302442044817408 ≠ 1
      rw [mod_23_11]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 83803558326862492991489)^11971936903837498998784 ≠ 1
        rw [mod_23_7]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 83803558326862492991489)^41901779163431246495744 ≠ 1
        rw [mod_23_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_24_1 : (3 : ZMod 896806909887463561363457)^896806909887463561363456 = 1 :=
  powBits_cert 896806909887463561363457 3 896806909887463561363456 1 ((List.range 80).map (Nat.testBit 896806909887463561363456)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_24_2 : (3 : ZMod 896806909887463561363457)^448403454943731780681728 = 896806909887463561363456 :=
  powBits_cert 896806909887463561363457 3 448403454943731780681728 896806909887463561363456 ((List.range 79).map (Nat.testBit 448403454943731780681728)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_24_59 : (3 : ZMod 896806909887463561363457)^15200117116736670531584 = 175633516821582730660680 :=
  powBits_cert 896806909887463561363457 3 15200117116736670531584 175633516821582730660680 ((List.range 74).map (Nat.testBit 15200117116736670531584)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_24_103 : (3 : ZMod 896806909887463561363457)^8706863202790908362752 = 101615934227577646539931 :=
  powBits_cert 896806909887463561363457 3 8706863202790908362752 101615934227577646539931 ((List.range 73).map (Nat.testBit 8706863202790908362752)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_24 : Nat.Prime 896806909887463561363457 := by
  apply lucas_primality _ 3 mod_24_1
  intro q hq hd
  change q ∣ (2^67) * (59^1) * (103^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 103 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 896806909887463561363457)^8706863202790908362752 ≠ 1
    rw [mod_24_103]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 896806909887463561363457)^15200117116736670531584 ≠ 1
      rw [mod_24_59]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 896806909887463561363457)^448403454943731780681728 ≠ 1
      rw [mod_24_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_25_1 : (3 : ZMod 9716269038504295027179521)^9716269038504295027179520 = 1 :=
  powBits_cert 9716269038504295027179521 3 9716269038504295027179520 1 ((List.range 84).map (Nat.testBit 9716269038504295027179520)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_25_2 : (3 : ZMod 9716269038504295027179521)^4858134519252147513589760 = 9716269038504295027179520 :=
  powBits_cert 9716269038504295027179521 3 4858134519252147513589760 9716269038504295027179520 ((List.range 83).map (Nat.testBit 4858134519252147513589760)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_25_5 : (3 : ZMod 9716269038504295027179521)^1943253807700859005435904 = 7703509739720664423636042 :=
  powBits_cert 9716269038504295027179521 3 1943253807700859005435904 7703509739720664423636042 ((List.range 81).map (Nat.testBit 1943253807700859005435904)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_25_823 : (3 : ZMod 9716269038504295027179521)^11805916207174113034240 = 3956249455123113356947516 :=
  powBits_cert 9716269038504295027179521 3 11805916207174113034240 3956249455123113356947516 ((List.range 74).map (Nat.testBit 11805916207174113034240)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_25 : Nat.Prime 9716269038504295027179521 := by
  apply lucas_primality _ 3 mod_25_1
  intro q hq hd
  change q ∣ (2^71) * (5^1) * (823^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 823 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 9716269038504295027179521)^11805916207174113034240 ≠ 1
    rw [mod_25_823]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 9716269038504295027179521)^1943253807700859005435904 ≠ 1
      rw [mod_25_5]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 9716269038504295027179521)^4858134519252147513589760 ≠ 1
      rw [mod_25_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_26_1 : (3 : ZMod 10144823796824715330322433)^10144823796824715330322432 = 1 :=
  powBits_cert 10144823796824715330322433 3 10144823796824715330322432 1 ((List.range 84).map (Nat.testBit 10144823796824715330322432)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_26_2 : (3 : ZMod 10144823796824715330322433)^5072411898412357665161216 = 10144823796824715330322432 :=
  powBits_cert 10144823796824715330322433 3 5072411898412357665161216 10144823796824715330322432 ((List.range 83).map (Nat.testBit 5072411898412357665161216)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_26_13 : (3 : ZMod 10144823796824715330322433)^780371061294208871563264 = 9624556707174020703424913 :=
  powBits_cert 10144823796824715330322433 3 780371061294208871563264 9624556707174020703424913 ((List.range 80).map (Nat.testBit 780371061294208871563264)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_26_661 : (3 : ZMod 10144823796824715330322433)^15347691069326346944512 = 1889136332431610849768949 :=
  powBits_cert 10144823796824715330322433 3 15347691069326346944512 1889136332431610849768949 ((List.range 74).map (Nat.testBit 15347691069326346944512)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_26 : Nat.Prime 10144823796824715330322433 := by
  apply lucas_primality _ 3 mod_26_1
  intro q hq hd
  change q ∣ (2^70) * (13^1) * (661^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 661 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 10144823796824715330322433)^15347691069326346944512 ≠ 1
    rw [mod_26_661]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 10144823796824715330322433)^780371061294208871563264 ≠ 1
      rw [mod_26_13]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 10144823796824715330322433)^5072411898412357665161216 ≠ 1
      rw [mod_26_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_27_1 : (22 : ZMod 103136483985873051467120641)^103136483985873051467120640 = 1 :=
  powBits_cert 103136483985873051467120641 22 103136483985873051467120640 1 ((List.range 87).map (Nat.testBit 103136483985873051467120640)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_27_2 : (22 : ZMod 103136483985873051467120641)^51568241992936525733560320 = 103136483985873051467120640 :=
  powBits_cert 103136483985873051467120641 22 51568241992936525733560320 103136483985873051467120640 ((List.range 86).map (Nat.testBit 51568241992936525733560320)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_27_3 : (22 : ZMod 103136483985873051467120641)^34378827995291017155706880 = 73966871403746717000911363 :=
  powBits_cert 103136483985873051467120641 22 34378827995291017155706880 73966871403746717000911363 ((List.range 85).map (Nat.testBit 34378827995291017155706880)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_27_5 : (22 : ZMod 103136483985873051467120641)^20627296797174610293424128 = 59955343136292313401550825 :=
  powBits_cert 103136483985873051467120641 22 20627296797174610293424128 59955343136292313401550825 ((List.range 85).map (Nat.testBit 20627296797174610293424128)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_27_7 : (22 : ZMod 103136483985873051467120641)^14733783426553293066731520 = 11607999490782869185997113 :=
  powBits_cert 103136483985873051467120641 22 14733783426553293066731520 11607999490782869185997113 ((List.range 84).map (Nat.testBit 14733783426553293066731520)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_27_13 : (22 : ZMod 103136483985873051467120641)^7933575691221003959009280 = 79892632719112533198935502 :=
  powBits_cert 103136483985873051467120641 22 7933575691221003959009280 79892632719112533198935502 ((List.range 83).map (Nat.testBit 7933575691221003959009280)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_27 : Nat.Prime 103136483985873051467120641 := by
  apply lucas_primality _ 22 mod_27_1
  intro q hq hd
  change q ∣ (2^76) * (3^1) * (5^1) * (7^1) * (13^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (22 : ZMod 103136483985873051467120641)^7933575691221003959009280 ≠ 1
    rw [mod_27_13]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (22 : ZMod 103136483985873051467120641)^14733783426553293066731520 ≠ 1
      rw [mod_27_7]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (22 : ZMod 103136483985873051467120641)^20627296797174610293424128 ≠ 1
        rw [mod_27_5]
        decide
      case inl =>
        rcases hq.dvd_mul.mp hd with hd | hd
        case inr =>
          have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (22 : ZMod 103136483985873051467120641)^34378827995291017155706880 ≠ 1
          rw [mod_27_3]
          decide
        case inl =>
          have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (22 : ZMod 103136483985873051467120641)^51568241992936525733560320 ≠ 1
          rw [mod_27_2]
          decide


set_option maxRecDepth 4096 in
private theorem mod_28_1 : (3 : ZMod 1078361831096249223837908993)^1078361831096249223837908992 = 1 :=
  powBits_cert 1078361831096249223837908993 3 1078361831096249223837908992 1 ((List.range 90).map (Nat.testBit 1078361831096249223837908992)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_28_2 : (3 : ZMod 1078361831096249223837908993)^539180915548124611918954496 = 1078361831096249223837908992 :=
  powBits_cert 1078361831096249223837908993 3 539180915548124611918954496 1078361831096249223837908992 ((List.range 89).map (Nat.testBit 539180915548124611918954496)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_28_223 : (3 : ZMod 1078361831096249223837908993)^4835703278458516698824704 = 304102655712770742244269283 :=
  powBits_cert 1078361831096249223837908993 3 4835703278458516698824704 304102655712770742244269283 ((List.range 83).map (Nat.testBit 4835703278458516698824704)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_28 : Nat.Prime 1078361831096249223837908993 := by
  apply lucas_primality _ 3 mod_28_1
  intro q hq hd
  change q ∣ (2^82) * (223^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 223 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 1078361831096249223837908993)^4835703278458516698824704 ≠ 1
    rw [mod_28_223]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 1078361831096249223837908993)^539180915548124611918954496 ≠ 1
    rw [mod_28_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_29_1 : (17 : ZMod 10920226928578945335120887809)^10920226928578945335120887808 = 1 :=
  powBits_cert 10920226928578945335120887809 17 10920226928578945335120887808 1 ((List.range 94).map (Nat.testBit 10920226928578945335120887808)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_29_2 : (17 : ZMod 10920226928578945335120887809)^5460113464289472667560443904 = 10920226928578945335120887808 :=
  powBits_cert 10920226928578945335120887809 17 5460113464289472667560443904 10920226928578945335120887808 ((List.range 93).map (Nat.testBit 5460113464289472667560443904)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_29_3 : (17 : ZMod 10920226928578945335120887809)^3640075642859648445040295936 = 6269318968721500074226538624 :=
  powBits_cert 10920226928578945335120887809 17 3640075642859648445040295936 6269318968721500074226538624 ((List.range 92).map (Nat.testBit 3640075642859648445040295936)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_29_3011 : (17 : ZMod 10920226928578945335120887809)^3626777458843887524118528 = 746537614223480539746053544 :=
  powBits_cert 10920226928578945335120887809 17 3626777458843887524118528 746537614223480539746053544 ((List.range 82).map (Nat.testBit 3626777458843887524118528)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_29 : Nat.Prime 10920226928578945335120887809 := by
  apply lucas_primality _ 17 mod_29_1
  intro q hq hd
  change q ∣ (2^80) * (3^1) * (3011^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 3011 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (17 : ZMod 10920226928578945335120887809)^3626777458843887524118528 ≠ 1
    rw [mod_29_3011]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (17 : ZMod 10920226928578945335120887809)^3640075642859648445040295936 ≠ 1
      rw [mod_29_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (17 : ZMod 10920226928578945335120887809)^5460113464289472667560443904 ≠ 1
      rw [mod_29_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_30_1 : (6 : ZMod 113348884847067631420451061761)^113348884847067631420451061760 = 1 :=
  powBits_cert 113348884847067631420451061761 6 113348884847067631420451061760 1 ((List.range 97).map (Nat.testBit 113348884847067631420451061760)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_30_2 : (6 : ZMod 113348884847067631420451061761)^56674442423533815710225530880 = 113348884847067631420451061760 :=
  powBits_cert 113348884847067631420451061761 6 56674442423533815710225530880 113348884847067631420451061760 ((List.range 96).map (Nat.testBit 56674442423533815710225530880)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_30_5 : (6 : ZMod 113348884847067631420451061761)^22669776969413526284090212352 = 70443143788256191182303003318 :=
  powBits_cert 113348884847067631420451061761 6 22669776969413526284090212352 70443143788256191182303003318 ((List.range 95).map (Nat.testBit 22669776969413526284090212352)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_30_293 : (6 : ZMod 113348884847067631420451061761)^386856262276681335905976320 = 65598280822195329540174629230 :=
  powBits_cert 113348884847067631420451061761 6 386856262276681335905976320 65598280822195329540174629230 ((List.range 89).map (Nat.testBit 386856262276681335905976320)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_30 : Nat.Prime 113348884847067631420451061761 := by
  apply lucas_primality _ 6 mod_30_1
  intro q hq hd
  change q ∣ (2^86) * (5^1) * (293^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 293 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (6 : ZMod 113348884847067631420451061761)^386856262276681335905976320 ≠ 1
    rw [mod_30_293]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (6 : ZMod 113348884847067631420451061761)^22669776969413526284090212352 ≠ 1
      rw [mod_30_5]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (6 : ZMod 113348884847067631420451061761)^56674442423533815710225530880 ≠ 1
      rw [mod_30_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_31_1 : (7 : ZMod 1278482575571976478902070542337)^1278482575571976478902070542336 = 1 :=
  powBits_cert 1278482575571976478902070542337 7 1278482575571976478902070542336 1 ((List.range 101).map (Nat.testBit 1278482575571976478902070542336)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_31_2 : (7 : ZMod 1278482575571976478902070542337)^639241287785988239451035271168 = 1278482575571976478902070542336 :=
  powBits_cert 1278482575571976478902070542337 7 639241287785988239451035271168 1278482575571976478902070542336 ((List.range 100).map (Nat.testBit 639241287785988239451035271168)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_31_3 : (7 : ZMod 1278482575571976478902070542337)^426160858523992159634023514112 = 1048449144407653839133286346330 :=
  powBits_cert 1278482575571976478902070542337 7 426160858523992159634023514112 1048449144407653839133286346330 ((List.range 99).map (Nat.testBit 426160858523992159634023514112)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_31_17 : (7 : ZMod 1278482575571976478902070542337)^75204857386586851700121796608 = 547630619698965950955973086515 :=
  powBits_cert 1278482575571976478902070542337 7 75204857386586851700121796608 547630619698965950955973086515 ((List.range 96).map (Nat.testBit 75204857386586851700121796608)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_31 : Nat.Prime 1278482575571976478902070542337 := by
  apply lucas_primality _ 7 mod_31_1
  intro q hq hd
  change q ∣ (2^88) * (3^5) * (17^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 1278482575571976478902070542337)^75204857386586851700121796608 ≠ 1
    rw [mod_31_17]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 1278482575571976478902070542337)^426160858523992159634023514112 ≠ 1
      rw [mod_31_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 1278482575571976478902070542337)^639241287785988239451035271168 ≠ 1
      rw [mod_31_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_32_1 : (7 : ZMod 13124640296503601674480515022849)^13124640296503601674480515022848 = 1 :=
  powBits_cert 13124640296503601674480515022849 7 13124640296503601674480515022848 1 ((List.range 104).map (Nat.testBit 13124640296503601674480515022848)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_32_2 : (7 : ZMod 13124640296503601674480515022849)^6562320148251800837240257511424 = 13124640296503601674480515022848 :=
  powBits_cert 13124640296503601674480515022849 7 6562320148251800837240257511424 13124640296503601674480515022848 ((List.range 103).map (Nat.testBit 6562320148251800837240257511424)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_32_3 : (7 : ZMod 13124640296503601674480515022849)^4374880098834533891493505007616 = 2564206447568821285355090755597 :=
  powBits_cert 13124640296503601674480515022849 7 4374880098834533891493505007616 2564206447568821285355090755597 ((List.range 102).map (Nat.testBit 4374880098834533891493505007616)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_32_19 : (7 : ZMod 13124640296503601674480515022849)^690770541921242193393711316992 = 4774756341145441745910070091289 :=
  powBits_cert 13124640296503601674480515022849 7 690770541921242193393711316992 4774756341145441745910070091289 ((List.range 100).map (Nat.testBit 690770541921242193393711316992)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_32_31 : (7 : ZMod 13124640296503601674480515022849)^423375493435600054015500484608 = 8581339247030638002295133143774 :=
  powBits_cert 13124640296503601674480515022849 7 423375493435600054015500484608 8581339247030638002295133143774 ((List.range 99).map (Nat.testBit 423375493435600054015500484608)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_32 : Nat.Prime 13124640296503601674480515022849 := by
  apply lucas_primality _ 7 mod_32_1
  intro q hq hd
  change q ∣ (2^91) * (3^2) * (19^1) * (31^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 13124640296503601674480515022849)^423375493435600054015500484608 ≠ 1
    rw [mod_32_31]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 13124640296503601674480515022849)^690770541921242193393711316992 ≠ 1
      rw [mod_32_19]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 13124640296503601674480515022849)^4374880098834533891493505007616 ≠ 1
        rw [mod_32_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 13124640296503601674480515022849)^6562320148251800837240257511424 ≠ 1
        rw [mod_32_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_33_1 : (13 : ZMod 137262791555962964880814893957121)^137262791555962964880814893957120 = 1 :=
  powBits_cert 137262791555962964880814893957121 13 137262791555962964880814893957120 1 ((List.range 107).map (Nat.testBit 137262791555962964880814893957120)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_33_2 : (13 : ZMod 137262791555962964880814893957121)^68631395777981482440407446978560 = 137262791555962964880814893957120 :=
  powBits_cert 137262791555962964880814893957121 13 68631395777981482440407446978560 137262791555962964880814893957120 ((List.range 106).map (Nat.testBit 68631395777981482440407446978560)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_33_3 : (13 : ZMod 137262791555962964880814893957121)^45754263851987654960271631319040 = 47058217983678872791857297127468 :=
  powBits_cert 137262791555962964880814893957121 13 45754263851987654960271631319040 47058217983678872791857297127468 ((List.range 106).map (Nat.testBit 45754263851987654960271631319040)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_33_5 : (13 : ZMod 137262791555962964880814893957121)^27452558311192592976162978791424 = 116378211070805188227098237848906 :=
  powBits_cert 137262791555962964880814893957121 13 27452558311192592976162978791424 116378211070805188227098237848906 ((List.range 105).map (Nat.testBit 27452558311192592976162978791424)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_33_7 : (13 : ZMod 137262791555962964880814893957121)^19608970222280423554402127708160 = 58332795532298713947629154831915 :=
  powBits_cert 137262791555962964880814893957121 13 19608970222280423554402127708160 58332795532298713947629154831915 ((List.range 104).map (Nat.testBit 19608970222280423554402127708160)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_33_11 : (13 : ZMod 137262791555962964880814893957121)^12478435595996633170983172177920 = 70933924265904893914543009261679 :=
  powBits_cert 137262791555962964880814893957121 13 12478435595996633170983172177920 70933924265904893914543009261679 ((List.range 104).map (Nat.testBit 12478435595996633170983172177920)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_33 : Nat.Prime 137262791555962964880814893957121 := by
  apply lucas_primality _ 13 mod_33_1
  intro q hq hd
  change q ∣ (2^95) * (3^2) * (5^1) * (7^1) * (11^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (13 : ZMod 137262791555962964880814893957121)^12478435595996633170983172177920 ≠ 1
    rw [mod_33_11]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (13 : ZMod 137262791555962964880814893957121)^19608970222280423554402127708160 ≠ 1
      rw [mod_33_7]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (13 : ZMod 137262791555962964880814893957121)^27452558311192592976162978791424 ≠ 1
        rw [mod_33_5]
        decide
      case inl =>
        rcases hq.dvd_mul.mp hd with hd | hd
        case inr =>
          have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (13 : ZMod 137262791555962964880814893957121)^45754263851987654960271631319040 ≠ 1
          rw [mod_33_3]
          decide
        case inl =>
          have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (13 : ZMod 137262791555962964880814893957121)^68631395777981482440407446978560 ≠ 1
          rw [mod_33_2]
          decide


set_option maxRecDepth 4096 in
private theorem mod_34_1 : (3 : ZMod 1397426330426594386474928196026369)^1397426330426594386474928196026368 = 1 :=
  powBits_cert 1397426330426594386474928196026369 3 1397426330426594386474928196026368 1 ((List.range 111).map (Nat.testBit 1397426330426594386474928196026368)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_34_2 : (3 : ZMod 1397426330426594386474928196026369)^698713165213297193237464098013184 = 1397426330426594386474928196026368 :=
  powBits_cert 1397426330426594386474928196026369 3 698713165213297193237464098013184 1397426330426594386474928196026368 ((List.range 110).map (Nat.testBit 698713165213297193237464098013184)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_34_8819 : (3 : ZMod 1397426330426594386474928196026369)^158456325028528675187087900672 = 237437742858429716193105735948722 :=
  powBits_cert 1397426330426594386474928196026369 3 158456325028528675187087900672 237437742858429716193105735948722 ((List.range 98).map (Nat.testBit 158456325028528675187087900672)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_34 : Nat.Prime 1397426330426594386474928196026369 := by
  apply lucas_primality _ 3 mod_34_1
  intro q hq hd
  change q ∣ (2^97) * (8819^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 8819 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 1397426330426594386474928196026369)^158456325028528675187087900672 ≠ 1
    rw [mod_34_8819]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 1397426330426594386474928196026369)^698713165213297193237464098013184 ≠ 1
    rw [mod_34_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_35_1 : (3 : ZMod 14996306600699953819705998919598081)^14996306600699953819705998919598080 = 1 :=
  powBits_cert 14996306600699953819705998919598081 3 14996306600699953819705998919598080 1 ((List.range 114).map (Nat.testBit 14996306600699953819705998919598080)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_35_2 : (3 : ZMod 14996306600699953819705998919598081)^7498153300349976909852999459799040 = 14996306600699953819705998919598080 :=
  powBits_cert 14996306600699953819705998919598081 3 7498153300349976909852999459799040 14996306600699953819705998919598080 ((List.range 113).map (Nat.testBit 7498153300349976909852999459799040)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_35_5 : (3 : ZMod 14996306600699953819705998919598081)^2999261320139990763941199783919616 = 13698724500231531561748223826565256 :=
  powBits_cert 14996306600699953819705998919598081 3 2999261320139990763941199783919616 13698724500231531561748223826565256 ((List.range 112).map (Nat.testBit 2999261320139990763941199783919616)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_35_7 : (3 : ZMod 14996306600699953819705998919598081)^2142329514385707688529428417085440 = 6094136924206386877208401557483730 :=
  powBits_cert 14996306600699953819705998919598081 3 2142329514385707688529428417085440 6094136924206386877208401557483730 ((List.range 111).map (Nat.testBit 2142329514385707688529428417085440)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_35_13 : (3 : ZMod 14996306600699953819705998919598081)^1153562046207688755361999916892160 = 1479007446370072104943345290242610 :=
  powBits_cert 14996306600699953819705998919598081 3 1153562046207688755361999916892160 1479007446370072104943345290242610 ((List.range 110).map (Nat.testBit 1153562046207688755361999916892160)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_35 : Nat.Prime 14996306600699953819705998919598081 := by
  apply lucas_primality _ 3 mod_35_1
  intro q hq hd
  change q ∣ (2^101) * (5^1) * (7^1) * (13^2) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 14996306600699953819705998919598081)^1153562046207688755361999916892160 ≠ 1
    rw [mod_35_13]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 14996306600699953819705998919598081)^2142329514385707688529428417085440 ≠ 1
      rw [mod_35_7]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 14996306600699953819705998919598081)^2999261320139990763941199783919616 ≠ 1
        rw [mod_35_5]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 14996306600699953819705998919598081)^7498153300349976909852999459799040 ≠ 1
        rw [mod_35_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_36_1 : (3 : ZMod 151408187691259719714766230850109441)^151408187691259719714766230850109440 = 1 :=
  powBits_cert 151408187691259719714766230850109441 3 151408187691259719714766230850109440 1 ((List.range 117).map (Nat.testBit 151408187691259719714766230850109440)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_36_2 : (3 : ZMod 151408187691259719714766230850109441)^75704093845629859857383115425054720 = 151408187691259719714766230850109440 :=
  powBits_cert 151408187691259719714766230850109441 3 75704093845629859857383115425054720 151408187691259719714766230850109440 ((List.range 116).map (Nat.testBit 75704093845629859857383115425054720)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_36_5 : (3 : ZMod 151408187691259719714766230850109441)^30281637538251943942953246170021888 = 387499089852748308088946439380244 :=
  powBits_cert 151408187691259719714766230850109441 3 30281637538251943942953246170021888 387499089852748308088946439380244 ((List.range 115).map (Nat.testBit 30281637538251943942953246170021888)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_36_1493 : (3 : ZMod 151408187691259719714766230850109441)^101412048018258352119736256430080 = 18927932028373787099470692202740007 :=
  powBits_cert 151408187691259719714766230850109441 3 101412048018258352119736256430080 18927932028373787099470692202740007 ((List.range 107).map (Nat.testBit 101412048018258352119736256430080)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_36 : Nat.Prime 151408187691259719714766230850109441 := by
  apply lucas_primality _ 3 mod_36_1
  intro q hq hd
  change q ∣ (2^104) * (5^1) * (1493^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 1493 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 151408187691259719714766230850109441)^101412048018258352119736256430080 ≠ 1
    rw [mod_36_1493]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 151408187691259719714766230850109441)^30281637538251943942953246170021888 ≠ 1
      rw [mod_36_5]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 151408187691259719714766230850109441)^75704093845629859857383115425054720 ≠ 1
      rw [mod_36_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_37_1 : (3 : ZMod 1574564022350686478351873011835994113)^1574564022350686478351873011835994112 = 1 :=
  powBits_cert 1574564022350686478351873011835994113 3 1574564022350686478351873011835994112 1 ((List.range 121).map (Nat.testBit 1574564022350686478351873011835994112)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_37_2 : (3 : ZMod 1574564022350686478351873011835994113)^787282011175343239175936505917997056 = 1574564022350686478351873011835994112 :=
  powBits_cert 1574564022350686478351873011835994113 3 787282011175343239175936505917997056 1574564022350686478351873011835994112 ((List.range 120).map (Nat.testBit 787282011175343239175936505917997056)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_37_1213 : (3 : ZMod 1574564022350686478351873011835994113)^1298074214633706907132624082305024 = 719976847566514678697633487286938419 :=
  powBits_cert 1574564022350686478351873011835994113 3 1298074214633706907132624082305024 719976847566514678697633487286938419 ((List.range 111).map (Nat.testBit 1298074214633706907132624082305024)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_37 : Nat.Prime 1574564022350686478351873011835994113 := by
  apply lucas_primality _ 3 mod_37_1
  intro q hq hd
  change q ∣ (2^110) * (1213^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 1213 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 1574564022350686478351873011835994113)^1298074214633706907132624082305024 ≠ 1
    rw [mod_37_1213]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 1574564022350686478351873011835994113)^787282011175343239175936505917997056 ≠ 1
    rw [mod_37_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_38_1 : (3 : ZMod 16392081182394450823270776911347843073)^16392081182394450823270776911347843072 = 1 :=
  powBits_cert 16392081182394450823270776911347843073 3 16392081182394450823270776911347843072 1 ((List.range 124).map (Nat.testBit 16392081182394450823270776911347843072)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_38_2 : (3 : ZMod 16392081182394450823270776911347843073)^8196040591197225411635388455673921536 = 16392081182394450823270776911347843072 :=
  powBits_cert 16392081182394450823270776911347843073 3 8196040591197225411635388455673921536 16392081182394450823270776911347843072 ((List.range 123).map (Nat.testBit 8196040591197225411635388455673921536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_38_7 : (3 : ZMod 16392081182394450823270776911347843073)^2341725883199207260467253844478263296 = 15935497182667789547045825172821138699 :=
  powBits_cert 16392081182394450823270776911347843073 3 2341725883199207260467253844478263296 15935497182667789547045825172821138699 ((List.range 121).map (Nat.testBit 2341725883199207260467253844478263296)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_38_11 : (3 : ZMod 16392081182394450823270776911347843073)^1490189198399495529388252446486167552 = 1744396591916630438144501241676872256 :=
  powBits_cert 16392081182394450823270776911347843073 3 1490189198399495529388252446486167552 1744396591916630438144501241676872256 ((List.range 121).map (Nat.testBit 1490189198399495529388252446486167552)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_38_41 : (3 : ZMod 16392081182394450823270776911347843073)^399806858107181727396848217349947392 = 13015304067601131745403616232659929958 :=
  powBits_cert 16392081182394450823270776911347843073 3 399806858107181727396848217349947392 13015304067601131745403616232659929958 ((List.range 119).map (Nat.testBit 399806858107181727396848217349947392)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_38 : Nat.Prime 16392081182394450823270776911347843073 := by
  apply lucas_primality _ 3 mod_38_1
  intro q hq hd
  change q ∣ (2^112) * (7^1) * (11^1) * (41^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 16392081182394450823270776911347843073)^399806858107181727396848217349947392 ≠ 1
    rw [mod_38_41]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 16392081182394450823270776911347843073)^1490189198399495529388252446486167552 ≠ 1
      rw [mod_38_11]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 16392081182394450823270776911347843073)^2341725883199207260467253844478263296 ≠ 1
        rw [mod_38_7]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 16392081182394450823270776911347843073)^8196040591197225411635388455673921536 ≠ 1
        rw [mod_38_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_39_1 : (3 : ZMod 167565804218635957227936177536590938113)^167565804218635957227936177536590938112 = 1 :=
  powBits_cert 167565804218635957227936177536590938113 3 167565804218635957227936177536590938112 1 ((List.range 127).map (Nat.testBit 167565804218635957227936177536590938112)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_39_2 : (3 : ZMod 167565804218635957227936177536590938113)^83782902109317978613968088768295469056 = 167565804218635957227936177536590938112 :=
  powBits_cert 167565804218635957227936177536590938113 3 83782902109317978613968088768295469056 167565804218635957227936177536590938112 ((List.range 126).map (Nat.testBit 83782902109317978613968088768295469056)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_39_2017 : (3 : ZMod 167565804218635957227936177536590938113)^83076749736557242056487941267521536 = 51415781500645793324642927041421578538 :=
  powBits_cert 167565804218635957227936177536590938113 3 83076749736557242056487941267521536 51415781500645793324642927041421578538 ((List.range 117).map (Nat.testBit 83076749736557242056487941267521536)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_39 : Nat.Prime 167565804218635957227936177536590938113 := by
  apply lucas_primality _ 3 mod_39_1
  intro q hq hd
  change q ∣ (2^116) * (2017^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 2017 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 167565804218635957227936177536590938113)^83076749736557242056487941267521536 ≠ 1
    rw [mod_39_2017]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 167565804218635957227936177536590938113)^83782902109317978613968088768295469056 ≠ 1
    rw [mod_39_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_40_1 : (31 : ZMod 1731153311010379809973095720132613767169)^1731153311010379809973095720132613767168 = 1 :=
  powBits_cert 1731153311010379809973095720132613767169 31 1731153311010379809973095720132613767168 1 ((List.range 131).map (Nat.testBit 1731153311010379809973095720132613767168)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_40_2 : (31 : ZMod 1731153311010379809973095720132613767169)^865576655505189904986547860066306883584 = 1731153311010379809973095720132613767168 :=
  powBits_cert 1731153311010379809973095720132613767169 31 865576655505189904986547860066306883584 1731153311010379809973095720132613767168 ((List.range 130).map (Nat.testBit 865576655505189904986547860066306883584)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_40_3 : (31 : ZMod 1731153311010379809973095720132613767169)^577051103670126603324365240044204589056 = 615744156573090369431297380451800644408 :=
  powBits_cert 1731153311010379809973095720132613767169 31 577051103670126603324365240044204589056 615744156573090369431297380451800644408 ((List.range 129).map (Nat.testBit 577051103670126603324365240044204589056)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_40_23 : (31 : ZMod 1731153311010379809973095720132613767169)^75267535261320861303178074788374511616 = 1671387020104356989484769732316199102383 :=
  powBits_cert 1731153311010379809973095720132613767169 31 75267535261320861303178074788374511616 1671387020104356989484769732316199102383 ((List.range 126).map (Nat.testBit 75267535261320861303178074788374511616)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_40_151 : (31 : ZMod 1731153311010379809973095720132613767169)^11464591463644899403795335894917971968 = 1572627550861604294848187636641304860008 :=
  powBits_cert 1731153311010379809973095720132613767169 31 11464591463644899403795335894917971968 1572627550861604294848187636641304860008 ((List.range 124).map (Nat.testBit 11464591463644899403795335894917971968)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_40 : Nat.Prime 1731153311010379809973095720132613767169 := by
  apply lucas_primality _ 31 mod_40_1
  intro q hq hd
  change q ∣ (2^117) * (3^1) * (23^1) * (151^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 151 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (31 : ZMod 1731153311010379809973095720132613767169)^11464591463644899403795335894917971968 ≠ 1
    rw [mod_40_151]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (31 : ZMod 1731153311010379809973095720132613767169)^75267535261320861303178074788374511616 ≠ 1
      rw [mod_40_23]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (31 : ZMod 1731153311010379809973095720132613767169)^577051103670126603324365240044204589056 ≠ 1
        rw [mod_40_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (31 : ZMod 1731153311010379809973095720132613767169)^865576655505189904986547860066306883584 ≠ 1
        rw [mod_40_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_41_1 : (10 : ZMod 17992430150944621255625932367954744180737)^17992430150944621255625932367954744180736 = 1 :=
  powBits_cert 17992430150944621255625932367954744180737 10 17992430150944621255625932367954744180736 1 ((List.range 134).map (Nat.testBit 17992430150944621255625932367954744180736)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_41_2 : (10 : ZMod 17992430150944621255625932367954744180737)^8996215075472310627812966183977372090368 = 17992430150944621255625932367954744180736 :=
  powBits_cert 17992430150944621255625932367954744180737 10 8996215075472310627812966183977372090368 17992430150944621255625932367954744180736 ((List.range 133).map (Nat.testBit 8996215075472310627812966183977372090368)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_41_3 : (10 : ZMod 17992430150944621255625932367954744180737)^5997476716981540418541977455984914726912 = 7767832073383912279339378969200445953640 :=
  powBits_cert 17992430150944621255625932367954744180737 10 5997476716981540418541977455984914726912 7767832073383912279339378969200445953640 ((List.range 133).map (Nat.testBit 5997476716981540418541977455984914726912)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_41_47 : (10 : ZMod 17992430150944621255625932367954744180737)^382817662786055771396296433360739237888 = 418778647965817270944861229304521216833 :=
  powBits_cert 17992430150944621255625932367954744180737 10 382817662786055771396296433360739237888 418778647965817270944861229304521216833 ((List.range 129).map (Nat.testBit 382817662786055771396296433360739237888)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_41 : Nat.Prime 17992430150944621255625932367954744180737 := by
  apply lucas_primality _ 10 mod_41_1
  intro q hq hd
  change q ∣ (2^125) * (3^2) * (47^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (10 : ZMod 17992430150944621255625932367954744180737)^382817662786055771396296433360739237888 ≠ 1
    rw [mod_41_47]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (10 : ZMod 17992430150944621255625932367954744180737)^5997476716981540418541977455984914726912 ≠ 1
      rw [mod_41_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (10 : ZMod 17992430150944621255625932367954744180737)^8996215075472310627812966183977372090368 ≠ 1
      rw [mod_41_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_42_1 : (19 : ZMod 181024902289956122899023675925459567116289)^181024902289956122899023675925459567116288 = 1 :=
  powBits_cert 181024902289956122899023675925459567116289 19 181024902289956122899023675925459567116288 1 ((List.range 138).map (Nat.testBit 181024902289956122899023675925459567116288)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_42_2 : (19 : ZMod 181024902289956122899023675925459567116289)^90512451144978061449511837962729783558144 = 181024902289956122899023675925459567116288 :=
  powBits_cert 181024902289956122899023675925459567116289 19 90512451144978061449511837962729783558144 181024902289956122899023675925459567116288 ((List.range 137).map (Nat.testBit 90512451144978061449511837962729783558144)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_42_3 : (19 : ZMod 181024902289956122899023675925459567116289)^60341634096652040966341225308486522372096 = 63504311396434948483019573645955928858084 :=
  powBits_cert 181024902289956122899023675925459567116289 19 60341634096652040966341225308486522372096 63504311396434948483019573645955928858084 ((List.range 136).map (Nat.testBit 60341634096652040966341225308486522372096)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_42_13 : (19 : ZMod 181024902289956122899023675925459567116289)^13924992483842778684540282763496889778176 = 2168205987027436556265401205268062768135 :=
  powBits_cert 181024902289956122899023675925459567116289 19 13924992483842778684540282763496889778176 2168205987027436556265401205268062768135 ((List.range 134).map (Nat.testBit 13924992483842778684540282763496889778176)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_42_97 : (19 : ZMod 181024902289956122899023675925459567116289)^1866236106082021885556945112633603784704 = 172121760228101669781640775708774066993724 :=
  powBits_cert 181024902289956122899023675925459567116289 19 1866236106082021885556945112633603784704 172121760228101669781640775708774066993724 ((List.range 131).map (Nat.testBit 1866236106082021885556945112633603784704)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_42 : Nat.Prime 181024902289956122899023675925459567116289 := by
  apply lucas_primality _ 19 mod_42_1
  intro q hq hd
  change q ∣ (2^122) * (3^3) * (13^1) * (97^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (19 : ZMod 181024902289956122899023675925459567116289)^1866236106082021885556945112633603784704 ≠ 1
    rw [mod_42_97]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (19 : ZMod 181024902289956122899023675925459567116289)^13924992483842778684540282763496889778176 ≠ 1
      rw [mod_42_13]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (19 : ZMod 181024902289956122899023675925459567116289)^60341634096652040966341225308486522372096 ≠ 1
        rw [mod_42_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (19 : ZMod 181024902289956122899023675925459567116289)^90512451144978061449511837962729783558144 ≠ 1
        rw [mod_42_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_43_1 : (3 : ZMod 1912386902095674164664165293766537348382721)^1912386902095674164664165293766537348382720 = 1 :=
  powBits_cert 1912386902095674164664165293766537348382721 3 1912386902095674164664165293766537348382720 1 ((List.range 141).map (Nat.testBit 1912386902095674164664165293766537348382720)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_43_2 : (3 : ZMod 1912386902095674164664165293766537348382721)^956193451047837082332082646883268674191360 = 1912386902095674164664165293766537348382720 :=
  powBits_cert 1912386902095674164664165293766537348382721 3 956193451047837082332082646883268674191360 1912386902095674164664165293766537348382720 ((List.range 140).map (Nat.testBit 956193451047837082332082646883268674191360)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_43_5 : (3 : ZMod 1912386902095674164664165293766537348382721)^382477380419134832932833058753307469676544 = 1673958056745700598058710298539453917521530 :=
  powBits_cert 1912386902095674164664165293766537348382721 3 382477380419134832932833058753307469676544 1673958056745700598058710298539453917521530 ((List.range 139).map (Nat.testBit 382477380419134832932833058753307469676544)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_43_281 : (3 : ZMod 1912386902095674164664165293766537348382721)^6805647338418769269267492148635364229120 = 1332573843088955290435630464497065747287329 :=
  powBits_cert 1912386902095674164664165293766537348382721 3 6805647338418769269267492148635364229120 1332573843088955290435630464497065747287329 ((List.range 133).map (Nat.testBit 6805647338418769269267492148635364229120)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_43 : Nat.Prime 1912386902095674164664165293766537348382721 := by
  apply lucas_primality _ 3 mod_43_1
  intro q hq hd
  change q ∣ (2^130) * (5^1) * (281^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 281 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 1912386902095674164664165293766537348382721)^6805647338418769269267492148635364229120 ≠ 1
    rw [mod_43_281]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 1912386902095674164664165293766537348382721)^382477380419134832932833058753307469676544 ≠ 1
      rw [mod_43_5]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 1912386902095674164664165293766537348382721)^956193451047837082332082646883268674191360 ≠ 1
      rw [mod_43_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_44_1 : (11 : ZMod 19338927476850774755550505689562250993467393)^19338927476850774755550505689562250993467392 = 1 :=
  powBits_cert 19338927476850774755550505689562250993467393 11 19338927476850774755550505689562250993467392 1 ((List.range 144).map (Nat.testBit 19338927476850774755550505689562250993467392)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_44_2 : (11 : ZMod 19338927476850774755550505689562250993467393)^9669463738425387377775252844781125496733696 = 19338927476850774755550505689562250993467392 :=
  powBits_cert 19338927476850774755550505689562250993467393 11 9669463738425387377775252844781125496733696 19338927476850774755550505689562250993467392 ((List.range 143).map (Nat.testBit 9669463738425387377775252844781125496733696)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_44_3 : (11 : ZMod 19338927476850774755550505689562250993467393)^6446309158950258251850168563187416997822464 = 14058256754613145453504193828074613849528999 :=
  powBits_cert 19338927476850774755550505689562250993467393 11 6446309158950258251850168563187416997822464 14058256754613145453504193828074613849528999 ((List.range 143).map (Nat.testBit 6446309158950258251850168563187416997822464)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_44_37 : (11 : ZMod 19338927476850774755550505689562250993467393)^522673715590561479879743397015195972796416 = 6906433880816451197829103778050324439255843 :=
  powBits_cert 19338927476850774755550505689562250993467393 11 522673715590561479879743397015195972796416 6906433880816451197829103778050324439255843 ((List.range 139).map (Nat.testBit 522673715590561479879743397015195972796416)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_44 : Nat.Prime 19338927476850774755550505689562250993467393 := by
  apply lucas_primality _ 11 mod_44_1
  intro q hq hd
  change q ∣ (2^137) * (3^1) * (37^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (11 : ZMod 19338927476850774755550505689562250993467393)^522673715590561479879743397015195972796416 ≠ 1
    rw [mod_44_37]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 19338927476850774755550505689562250993467393)^6446309158950258251850168563187416997822464 ≠ 1
      rw [mod_44_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 19338927476850774755550505689562250993467393)^9669463738425387377775252844781125496733696 ≠ 1
      rw [mod_44_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_45_1 : (11 : ZMod 197570664493232239394543004071744077717045249)^197570664493232239394543004071744077717045248 = 1 :=
  powBits_cert 197570664493232239394543004071744077717045249 11 197570664493232239394543004071744077717045248 1 ((List.range 148).map (Nat.testBit 197570664493232239394543004071744077717045248)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_45_2 : (11 : ZMod 197570664493232239394543004071744077717045249)^98785332246616119697271502035872038858522624 = 197570664493232239394543004071744077717045248 :=
  powBits_cert 197570664493232239394543004071744077717045249 11 98785332246616119697271502035872038858522624 197570664493232239394543004071744077717045248 ((List.range 147).map (Nat.testBit 98785332246616119697271502035872038858522624)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_45_3 : (11 : ZMod 197570664493232239394543004071744077717045249)^65856888164410746464847668023914692572348416 = 22655519423358992844000516643522008577044082 :=
  powBits_cert 197570664493232239394543004071744077717045249 11 65856888164410746464847668023914692572348416 22655519423358992844000516643522008577044082 ((List.range 146).map (Nat.testBit 65856888164410746464847668023914692572348416)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_45_7 : (11 : ZMod 197570664493232239394543004071744077717045249)^28224380641890319913506143438820582531006464 = 165898127575504629297727694596356634604720578 :=
  powBits_cert 197570664493232239394543004071744077717045249 11 28224380641890319913506143438820582531006464 165898127575504629297727694596356634604720578 ((List.range 145).map (Nat.testBit 28224380641890319913506143438820582531006464)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_45 : Nat.Prime 197570664493232239394543004071744077717045249 := by
  apply lucas_primality _ 11 mod_45_1
  intro q hq hd
  change q ∣ (2^138) * (3^4) * (7^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (11 : ZMod 197570664493232239394543004071744077717045249)^28224380641890319913506143438820582531006464 ≠ 1
    rw [mod_45_7]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 197570664493232239394543004071744077717045249)^65856888164410746464847668023914692572348416 ≠ 1
      rw [mod_45_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 197570664493232239394543004071744077717045249)^98785332246616119697271502035872038858522624 ≠ 1
      rw [mod_45_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_46_1 : (5 : ZMod 1994522898693582607221100803009987832191123457)^1994522898693582607221100803009987832191123456 = 1 :=
  powBits_cert 1994522898693582607221100803009987832191123457 5 1994522898693582607221100803009987832191123456 1 ((List.range 151).map (Nat.testBit 1994522898693582607221100803009987832191123456)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_46_2 : (5 : ZMod 1994522898693582607221100803009987832191123457)^997261449346791303610550401504993916095561728 = 1994522898693582607221100803009987832191123456 :=
  powBits_cert 1994522898693582607221100803009987832191123457 5 997261449346791303610550401504993916095561728 1994522898693582607221100803009987832191123456 ((List.range 150).map (Nat.testBit 997261449346791303610550401504993916095561728)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_46_3 : (5 : ZMod 1994522898693582607221100803009987832191123457)^664840966231194202407033601003329277397041152 = 1886494741453768872414679729062604429489535927 :=
  powBits_cert 1994522898693582607221100803009987832191123457 5 664840966231194202407033601003329277397041152 1886494741453768872414679729062604429489535927 ((List.range 149).map (Nat.testBit 664840966231194202407033601003329277397041152)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_46_53 : (5 : ZMod 1994522898693582607221100803009987832191123457)^37632507522520426551341524585094110041341952 = 1613617011734770682192282394559879359469979309 :=
  powBits_cert 1994522898693582607221100803009987832191123457 5 37632507522520426551341524585094110041341952 1613617011734770682192282394559879359469979309 ((List.range 145).map (Nat.testBit 37632507522520426551341524585094110041341952)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_46 : Nat.Prime 1994522898693582607221100803009987832191123457 := by
  apply lucas_primality _ 5 mod_46_1
  intro q hq hd
  change q ∣ (2^140) * (3^3) * (53^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 53 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 1994522898693582607221100803009987832191123457)^37632507522520426551341524585094110041341952 ≠ 1
    rw [mod_46_53]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 1994522898693582607221100803009987832191123457)^664840966231194202407033601003329277397041152 ≠ 1
      rw [mod_46_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 1994522898693582607221100803009987832191123457)^997261449346791303610550401504993916095561728 ≠ 1
      rw [mod_46_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_47_1 : (14 : ZMod 21114972762427502664181873752619886909029613569)^21114972762427502664181873752619886909029613568 = 1 :=
  powBits_cert 21114972762427502664181873752619886909029613569 14 21114972762427502664181873752619886909029613568 1 ((List.range 154).map (Nat.testBit 21114972762427502664181873752619886909029613568)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_47_2 : (14 : ZMod 21114972762427502664181873752619886909029613569)^10557486381213751332090936876309943454514806784 = 21114972762427502664181873752619886909029613568 :=
  powBits_cert 21114972762427502664181873752619886909029613569 14 10557486381213751332090936876309943454514806784 21114972762427502664181873752619886909029613568 ((List.range 153).map (Nat.testBit 10557486381213751332090936876309943454514806784)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_47_3 : (14 : ZMod 21114972762427502664181873752619886909029613569)^7038324254142500888060624584206628969676537856 = 3114746841402486824805007726083592965630584206 :=
  powBits_cert 21114972762427502664181873752619886909029613569 14 7038324254142500888060624584206628969676537856 3114746841402486824805007726083592965630584206 ((List.range 153).map (Nat.testBit 7038324254142500888060624584206628969676537856)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_47_6733 : (14 : ZMod 21114972762427502664181873752619886909029613569)^3136042293543368879278460382091175836778496 = 11616839842936960255696921795692332890871311850 :=
  powBits_cert 21114972762427502664181873752619886909029613569 14 3136042293543368879278460382091175836778496 11616839842936960255696921795692332890871311850 ((List.range 142).map (Nat.testBit 3136042293543368879278460382091175836778496)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_47 : Nat.Prime 21114972762427502664181873752619886909029613569 := by
  apply lucas_primality _ 14 mod_47_1
  intro q hq hd
  change q ∣ (2^138) * (3^2) * (6733^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 6733 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (14 : ZMod 21114972762427502664181873752619886909029613569)^3136042293543368879278460382091175836778496 ≠ 1
    rw [mod_47_6733]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (14 : ZMod 21114972762427502664181873752619886909029613569)^7038324254142500888060624584206628969676537856 ≠ 1
      rw [mod_47_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (14 : ZMod 21114972762427502664181873752619886909029613569)^10557486381213751332090936876309943454514806784 ≠ 1
      rw [mod_47_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_48_1 : (3 : ZMod 223057628662002925317425638092597073873192615937)^223057628662002925317425638092597073873192615936 = 1 :=
  powBits_cert 223057628662002925317425638092597073873192615937 3 223057628662002925317425638092597073873192615936 1 ((List.range 158).map (Nat.testBit 223057628662002925317425638092597073873192615936)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_48_2 : (3 : ZMod 223057628662002925317425638092597073873192615937)^111528814331001462658712819046298536936596307968 = 223057628662002925317425638092597073873192615936 :=
  powBits_cert 223057628662002925317425638092597073873192615937 3 111528814331001462658712819046298536936596307968 223057628662002925317425638092597073873192615936 ((List.range 157).map (Nat.testBit 111528814331001462658712819046298536936596307968)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_48_40009 : (3 : ZMod 223057628662002925317425638092597073873192615937)^5575186299632655785383929568162090376495104 = 169628110445256496483787884642870188660672527294 :=
  powBits_cert 223057628662002925317425638092597073873192615937 3 5575186299632655785383929568162090376495104 169628110445256496483787884642870188660672527294 ((List.range 143).map (Nat.testBit 5575186299632655785383929568162090376495104)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_48 : Nat.Prime 223057628662002925317425638092597073873192615937 := by
  apply lucas_primality _ 3 mod_48_1
  intro q hq hd
  change q ∣ (2^142) * (40009^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 40009 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 223057628662002925317425638092597073873192615937)^5575186299632655785383929568162090376495104 ≠ 1
    rw [mod_48_40009]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 223057628662002925317425638092597073873192615937)^111528814331001462658712819046298536936596307968 ≠ 1
    rw [mod_48_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_49_1 : (10 : ZMod 2276816881789182500258230692764307116314576551937)^2276816881789182500258230692764307116314576551936 = 1 :=
  powBits_cert 2276816881789182500258230692764307116314576551937 10 2276816881789182500258230692764307116314576551936 1 ((List.range 161).map (Nat.testBit 2276816881789182500258230692764307116314576551936)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_49_2 : (10 : ZMod 2276816881789182500258230692764307116314576551937)^1138408440894591250129115346382153558157288275968 = 2276816881789182500258230692764307116314576551936 :=
  powBits_cert 2276816881789182500258230692764307116314576551937 10 1138408440894591250129115346382153558157288275968 2276816881789182500258230692764307116314576551936 ((List.range 160).map (Nat.testBit 1138408440894591250129115346382153558157288275968)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_49_3 : (10 : ZMod 2276816881789182500258230692764307116314576551937)^758938960596394166752743564254769038771525517312 = 1757556395499358988731568068254303586712751465176 :=
  powBits_cert 2276816881789182500258230692764307116314576551937 10 758938960596394166752743564254769038771525517312 1757556395499358988731568068254303586712751465176 ((List.range 160).map (Nat.testBit 758938960596394166752743564254769038771525517312)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_49_709 : (10 : ZMod 2276816881789182500258230692764307116314576551937)^3211307308588409732381143431261364056861179904 = 1330811867670255676151928662348017307625165556143 :=
  powBits_cert 2276816881789182500258230692764307116314576551937 10 3211307308588409732381143431261364056861179904 1330811867670255676151928662348017307625165556143 ((List.range 152).map (Nat.testBit 3211307308588409732381143431261364056861179904)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_49 : Nat.Prime 2276816881789182500258230692764307116314576551937 := by
  apply lucas_primality _ 10 mod_49_1
  intro q hq hd
  change q ∣ (2^148) * (3^2) * (709^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 709 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (10 : ZMod 2276816881789182500258230692764307116314576551937)^3211307308588409732381143431261364056861179904 ≠ 1
    rw [mod_49_709]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (10 : ZMod 2276816881789182500258230692764307116314576551937)^758938960596394166752743564254769038771525517312 ≠ 1
      rw [mod_49_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (10 : ZMod 2276816881789182500258230692764307116314576551937)^1138408440894591250129115346382153558157288275968 ≠ 1
      rw [mod_49_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_50_1 : (3 : ZMod 22981542347951366004800520680075770686034986139649)^22981542347951366004800520680075770686034986139648 = 1 :=
  powBits_cert 22981542347951366004800520680075770686034986139649 3 22981542347951366004800520680075770686034986139648 1 ((List.range 164).map (Nat.testBit 22981542347951366004800520680075770686034986139648)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_50_2 : (3 : ZMod 22981542347951366004800520680075770686034986139649)^11490771173975683002400260340037885343017493069824 = 22981542347951366004800520680075770686034986139648 :=
  powBits_cert 22981542347951366004800520680075770686034986139649 3 11490771173975683002400260340037885343017493069824 22981542347951366004800520680075770686034986139648 ((List.range 163).map (Nat.testBit 11490771173975683002400260340037885343017493069824)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_50_83 : (3 : ZMod 22981542347951366004800520680075770686034986139649)^276886052384956216925307478073202056458252845056 = 7628406459597342582787396602594989724101282242825 :=
  powBits_cert 22981542347951366004800520680075770686034986139649 3 276886052384956216925307478073202056458252845056 7628406459597342582787396602594989724101282242825 ((List.range 158).map (Nat.testBit 276886052384956216925307478073202056458252845056)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_50_97 : (3 : ZMod 22981542347951366004800520680075770686034986139649)^236923116989189340255675470928616192639535939584 = 15483941474270630796470689789736274777449656422488 :=
  powBits_cert 22981542347951366004800520680075770686034986139649 3 236923116989189340255675470928616192639535939584 15483941474270630796470689789736274777449656422488 ((List.range 158).map (Nat.testBit 236923116989189340255675470928616192639535939584)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_50 : Nat.Prime 22981542347951366004800520680075770686034986139649 := by
  apply lucas_primality _ 3 mod_50_1
  intro q hq hd
  change q ∣ (2^151) * (83^1) * (97^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 22981542347951366004800520680075770686034986139649)^236923116989189340255675470928616192639535939584 ≠ 1
    rw [mod_50_97]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 83 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 22981542347951366004800520680075770686034986139649)^276886052384956216925307478073202056458252845056 ≠ 1
      rw [mod_50_83]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 22981542347951366004800520680075770686034986139649)^11490771173975683002400260340037885343017493069824 ≠ 1
      rw [mod_50_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_51_1 : (19 : ZMod 233183728034299725367302761688658515382213143429121)^233183728034299725367302761688658515382213143429120 = 1 :=
  powBits_cert 233183728034299725367302761688658515382213143429121 19 233183728034299725367302761688658515382213143429120 1 ((List.range 168).map (Nat.testBit 233183728034299725367302761688658515382213143429120)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_51_2 : (19 : ZMod 233183728034299725367302761688658515382213143429121)^116591864017149862683651380844329257691106571714560 = 233183728034299725367302761688658515382213143429120 :=
  powBits_cert 233183728034299725367302761688658515382213143429121 19 116591864017149862683651380844329257691106571714560 233183728034299725367302761688658515382213143429120 ((List.range 167).map (Nat.testBit 116591864017149862683651380844329257691106571714560)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_51_3 : (19 : ZMod 233183728034299725367302761688658515382213143429121)^77727909344766575122434253896219505127404381143040 = 175461174224255226049625577475501858270306034326515 :=
  powBits_cert 233183728034299725367302761688658515382213143429121 19 77727909344766575122434253896219505127404381143040 175461174224255226049625577475501858270306034326515 ((List.range 166).map (Nat.testBit 77727909344766575122434253896219505127404381143040)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_51_5 : (19 : ZMod 233183728034299725367302761688658515382213143429121)^46636745606859945073460552337731703076442628685824 = 107574300377520973991457827183712477474909606272494 :=
  powBits_cert 233183728034299725367302761688658515382213143429121 19 46636745606859945073460552337731703076442628685824 107574300377520973991457827183712477474909606272494 ((List.range 165).map (Nat.testBit 46636745606859945073460552337731703076442628685824)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_51_7 : (19 : ZMod 233183728034299725367302761688658515382213143429121)^33311961147757103623900394526951216483173306204160 = 143416230693902945176470876263674376382446070778057 :=
  powBits_cert 233183728034299725367302761688658515382213143429121 19 33311961147757103623900394526951216483173306204160 143416230693902945176470876263674376382446070778057 ((List.range 165).map (Nat.testBit 33311961147757103623900394526951216483173306204160)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_51_389 : (19 : ZMod 233183728034299725367302761688658515382213143429121)^599444030936503150044480107168787957280753582080 = 90721312416791374709996865040565865816285896173144 :=
  powBits_cert 233183728034299725367302761688658515382213143429121 19 599444030936503150044480107168787957280753582080 90721312416791374709996865040565865816285896173144 ((List.range 159).map (Nat.testBit 599444030936503150044480107168787957280753582080)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_51 : Nat.Prime 233183728034299725367302761688658515382213143429121 := by
  apply lucas_primality _ 19 mod_51_1
  intro q hq hd
  change q ∣ (2^152) * (3^1) * (5^1) * (7^1) * (389^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 389 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (19 : ZMod 233183728034299725367302761688658515382213143429121)^599444030936503150044480107168787957280753582080 ≠ 1
    rw [mod_51_389]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (19 : ZMod 233183728034299725367302761688658515382213143429121)^33311961147757103623900394526951216483173306204160 ≠ 1
      rw [mod_51_7]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (19 : ZMod 233183728034299725367302761688658515382213143429121)^46636745606859945073460552337731703076442628685824 ≠ 1
        rw [mod_51_5]
        decide
      case inl =>
        rcases hq.dvd_mul.mp hd with hd | hd
        case inr =>
          have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (19 : ZMod 233183728034299725367302761688658515382213143429121)^77727909344766575122434253896219505127404381143040 ≠ 1
          rw [mod_51_3]
          decide
        case inl =>
          have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (19 : ZMod 233183728034299725367302761688658515382213143429121)^116591864017149862683651380844329257691106571714560 ≠ 1
          rw [mod_51_2]
          decide


set_option maxRecDepth 4096 in
private theorem mod_52_1 : (5 : ZMod 2396497309813348060124492204446525081480815387344897)^2396497309813348060124492204446525081480815387344896 = 1 :=
  powBits_cert 2396497309813348060124492204446525081480815387344897 5 2396497309813348060124492204446525081480815387344896 1 ((List.range 171).map (Nat.testBit 2396497309813348060124492204446525081480815387344896)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_52_2 : (5 : ZMod 2396497309813348060124492204446525081480815387344897)^1198248654906674030062246102223262540740407693672448 = 2396497309813348060124492204446525081480815387344896 :=
  powBits_cert 2396497309813348060124492204446525081480815387344897 5 1198248654906674030062246102223262540740407693672448 2396497309813348060124492204446525081480815387344896 ((List.range 170).map (Nat.testBit 1198248654906674030062246102223262540740407693672448)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_52_7 : (5 : ZMod 2396497309813348060124492204446525081480815387344897)^342356758544764008589213172063789297354402198192128 = 184663485898360346993348293974442550258506214443095 :=
  powBits_cert 2396497309813348060124492204446525081480815387344897 5 342356758544764008589213172063789297354402198192128 184663485898360346993348293974442550258506214443095 ((List.range 168).map (Nat.testBit 342356758544764008589213172063789297354402198192128)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_52_937 : (5 : ZMod 2396497309813348060124492204446525081480815387344897)^2557627865329080106856448457253495284397881950208 = 2355081751203285499007842201324077818634370628658773 :=
  powBits_cert 2396497309813348060124492204446525081480815387344897 5 2557627865329080106856448457253495284397881950208 2355081751203285499007842201324077818634370628658773 ((List.range 161).map (Nat.testBit 2557627865329080106856448457253495284397881950208)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_52 : Nat.Prime 2396497309813348060124492204446525081480815387344897 := by
  apply lucas_primality _ 5 mod_52_1
  intro q hq hd
  change q ∣ (2^158) * (7^1) * (937^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 937 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 2396497309813348060124492204446525081480815387344897)^2557627865329080106856448457253495284397881950208 ≠ 1
    rw [mod_52_937]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 2396497309813348060124492204446525081480815387344897)^342356758544764008589213172063789297354402198192128 ≠ 1
      rw [mod_52_7]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 2396497309813348060124492204446525081480815387344897)^1198248654906674030062246102223262540740407693672448 ≠ 1
      rw [mod_52_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_53_1 : (5 : ZMod 24167391074903810655416132393796456013030500530651137)^24167391074903810655416132393796456013030500530651136 = 1 :=
  powBits_cert 24167391074903810655416132393796456013030500530651137 5 24167391074903810655416132393796456013030500530651136 1 ((List.range 175).map (Nat.testBit 24167391074903810655416132393796456013030500530651136)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_53_2 : (5 : ZMod 24167391074903810655416132393796456013030500530651137)^12083695537451905327708066196898228006515250265325568 = 24167391074903810655416132393796456013030500530651136 :=
  powBits_cert 24167391074903810655416132393796456013030500530651137 5 12083695537451905327708066196898228006515250265325568 24167391074903810655416132393796456013030500530651136 ((List.range 174).map (Nat.testBit 12083695537451905327708066196898228006515250265325568)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_53_3 : (5 : ZMod 24167391074903810655416132393796456013030500530651137)^8055797024967936885138710797932152004343500176883712 = 20243265423672678551368828435640494064257264666904157 :=
  powBits_cert 24167391074903810655416132393796456013030500530651137 5 8055797024967936885138710797932152004343500176883712 20243265423672678551368828435640494064257264666904157 ((List.range 173).map (Nat.testBit 8055797024967936885138710797932152004343500176883712)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_53_13 : (5 : ZMod 24167391074903810655416132393796456013030500530651137)^1859030082684908511955087107215112001002346194665472 = 19453049191929023549791374408148981629175786632517537 :=
  powBits_cert 24167391074903810655416132393796456013030500530651137 5 1859030082684908511955087107215112001002346194665472 19453049191929023549791374408148981629175786632517537 ((List.range 171).map (Nat.testBit 1859030082684908511955087107215112001002346194665472)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_53_53 : (5 : ZMod 24167391074903810655416132393796456013030500530651137)^455988510847241710479549667807480302132650953408512 = 4030858601286190431130921095039155734119466115128759 :=
  powBits_cert 24167391074903810655416132393796456013030500530651137 5 455988510847241710479549667807480302132650953408512 4030858601286190431130921095039155734119466115128759 ((List.range 169).map (Nat.testBit 455988510847241710479549667807480302132650953408512)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_53 : Nat.Prime 24167391074903810655416132393796456013030500530651137 := by
  apply lucas_primality _ 5 mod_53_1
  intro q hq hd
  change q ∣ (2^163) * (3^1) * (13^1) * (53^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 53 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 24167391074903810655416132393796456013030500530651137)^455988510847241710479549667807480302132650953408512 ≠ 1
    rw [mod_53_53]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 24167391074903810655416132393796456013030500530651137)^1859030082684908511955087107215112001002346194665472 ≠ 1
      rw [mod_53_13]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 24167391074903810655416132393796456013030500530651137)^8055797024967936885138710797932152004343500176883712 ≠ 1
        rw [mod_53_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 24167391074903810655416132393796456013030500530651137)^12083695537451905327708066196898228006515250265325568 ≠ 1
        rw [mod_53_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_54_1 : (7 : ZMod 251039213241054532454010536346010501720260221041901569)^251039213241054532454010536346010501720260221041901568 = 1 :=
  powBits_cert 251039213241054532454010536346010501720260221041901569 7 251039213241054532454010536346010501720260221041901568 1 ((List.range 178).map (Nat.testBit 251039213241054532454010536346010501720260221041901568)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_54_2 : (7 : ZMod 251039213241054532454010536346010501720260221041901569)^125519606620527266227005268173005250860130110520950784 = 251039213241054532454010536346010501720260221041901568 :=
  powBits_cert 251039213241054532454010536346010501720260221041901569 7 125519606620527266227005268173005250860130110520950784 251039213241054532454010536346010501720260221041901568 ((List.range 177).map (Nat.testBit 125519606620527266227005268173005250860130110520950784)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_54_3 : (7 : ZMod 251039213241054532454010536346010501720260221041901569)^83679737747018177484670178782003500573420073680633856 = 44441535029979311234054830335196771736530951414203304 :=
  powBits_cert 251039213241054532454010536346010501720260221041901569 7 83679737747018177484670178782003500573420073680633856 44441535029979311234054830335196771736530951414203304 ((List.range 176).map (Nat.testBit 83679737747018177484670178782003500573420073680633856)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_54_17 : (7 : ZMod 251039213241054532454010536346010501720260221041901569)^14767012543591443085530031549765323630603542414229504 = 25523674509333016690653577105935529925341956890336117 :=
  powBits_cert 251039213241054532454010536346010501720260221041901569 7 14767012543591443085530031549765323630603542414229504 25523674509333016690653577105935529925341956890336117 ((List.range 174).map (Nat.testBit 14767012543591443085530031549765323630603542414229504)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_54_421 : (7 : ZMod 251039213241054532454010536346010501720260221041901569)^596292668031008390627103411748243472019620477534208 = 204881152224878710989784168702043402936366190334082917 :=
  powBits_cert 251039213241054532454010536346010501720260221041901569 7 596292668031008390627103411748243472019620477534208 204881152224878710989784168702043402936366190334082917 ((List.range 169).map (Nat.testBit 596292668031008390627103411748243472019620477534208)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_54 : Nat.Prime 251039213241054532454010536346010501720260221041901569 := by
  apply lucas_primality _ 7 mod_54_1
  intro q hq hd
  change q ∣ (2^163) * (3^1) * (17^1) * (421^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 421 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 251039213241054532454010536346010501720260221041901569)^596292668031008390627103411748243472019620477534208 ≠ 1
    rw [mod_54_421]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 251039213241054532454010536346010501720260221041901569)^14767012543591443085530031549765323630603542414229504 ≠ 1
      rw [mod_54_17]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 251039213241054532454010536346010501720260221041901569)^83679737747018177484670178782003500573420073680633856 ≠ 1
        rw [mod_54_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 251039213241054532454010536346010501720260221041901569)^125519606620527266227005268173005250860130110520950784 ≠ 1
        rw [mod_54_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_55_1 : (14 : ZMod 2575984325893956247509086738752411799124760462947778561)^2575984325893956247509086738752411799124760462947778560 = 1 :=
  powBits_cert 2575984325893956247509086738752411799124760462947778561 14 2575984325893956247509086738752411799124760462947778560 1 ((List.range 181).map (Nat.testBit 2575984325893956247509086738752411799124760462947778560)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_55_2 : (14 : ZMod 2575984325893956247509086738752411799124760462947778561)^1287992162946978123754543369376205899562380231473889280 = 2575984325893956247509086738752411799124760462947778560 :=
  powBits_cert 2575984325893956247509086738752411799124760462947778561 14 1287992162946978123754543369376205899562380231473889280 2575984325893956247509086738752411799124760462947778560 ((List.range 180).map (Nat.testBit 1287992162946978123754543369376205899562380231473889280)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_55_3 : (14 : ZMod 2575984325893956247509086738752411799124760462947778561)^858661441964652082503028912917470599708253487649259520 = 202708996504538029911327357980022636426770770317219114 :=
  powBits_cert 2575984325893956247509086738752411799124760462947778561 14 858661441964652082503028912917470599708253487649259520 202708996504538029911327357980022636426770770317219114 ((List.range 180).map (Nat.testBit 858661441964652082503028912917470599708253487649259520)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_55_5 : (14 : ZMod 2575984325893956247509086738752411799124760462947778561)^515196865178791249501817347750482359824952092589555712 = 1769816706079363306647027055248268141613657256809825973 :=
  powBits_cert 2575984325893956247509086738752411799124760462947778561 14 515196865178791249501817347750482359824952092589555712 1769816706079363306647027055248268141613657256809825973 ((List.range 179).map (Nat.testBit 515196865178791249501817347750482359824952092589555712)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_55_17 : (14 : ZMod 2575984325893956247509086738752411799124760462947778561)^151528489758468014559358043456024223477927086055751680 = 424236003684559618547587581810306283468827602147092285 :=
  powBits_cert 2575984325893956247509086738752411799124760462947778561 14 151528489758468014559358043456024223477927086055751680 424236003684559618547587581810306283468827602147092285 ((List.range 177).map (Nat.testBit 151528489758468014559358043456024223477927086055751680)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_55 : Nat.Prime 2575984325893956247509086738752411799124760462947778561 := by
  apply lucas_primality _ 14 mod_55_1
  intro q hq hd
  change q ∣ (2^168) * (3^4) * (5^1) * (17^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (14 : ZMod 2575984325893956247509086738752411799124760462947778561)^151528489758468014559358043456024223477927086055751680 ≠ 1
    rw [mod_55_17]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (14 : ZMod 2575984325893956247509086738752411799124760462947778561)^515196865178791249501817347750482359824952092589555712 ≠ 1
      rw [mod_55_5]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (14 : ZMod 2575984325893956247509086738752411799124760462947778561)^858661441964652082503028912917470599708253487649259520 ≠ 1
        rw [mod_55_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (14 : ZMod 2575984325893956247509086738752411799124760462947778561)^1287992162946978123754543369376205899562380231473889280 ≠ 1
        rw [mod_55_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_56_1 : (5 : ZMod 26392895616152717735916629880184841413777611122332925953)^26392895616152717735916629880184841413777611122332925952 = 1 :=
  powBits_cert 26392895616152717735916629880184841413777611122332925953 5 26392895616152717735916629880184841413777611122332925952 1 ((List.range 185).map (Nat.testBit 26392895616152717735916629880184841413777611122332925952)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_56_2 : (5 : ZMod 26392895616152717735916629880184841413777611122332925953)^13196447808076358867958314940092420706888805561166462976 = 26392895616152717735916629880184841413777611122332925952 :=
  powBits_cert 26392895616152717735916629880184841413777611122332925953 5 13196447808076358867958314940092420706888805561166462976 26392895616152717735916629880184841413777611122332925952 ((List.range 184).map (Nat.testBit 13196447808076358867958314940092420706888805561166462976)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_56_3 : (5 : ZMod 26392895616152717735916629880184841413777611122332925953)^8797631872050905911972209960061613804592537040777641984 = 17721822351616077060579622190695294262250148987040615940 :=
  powBits_cert 26392895616152717735916629880184841413777611122332925953 5 8797631872050905911972209960061613804592537040777641984 17721822351616077060579622190695294262250148987040615940 ((List.range 183).map (Nat.testBit 8797631872050905911972209960061613804592537040777641984)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_56_3919 : (5 : ZMod 26392895616152717735916629880184841413777611122332925953)^6734599544820800647082579709156632154574537158033408 = 3596822343771682650413728628679307759169517484805334249 :=
  powBits_cert 26392895616152717735916629880184841413777611122332925953 5 6734599544820800647082579709156632154574537158033408 3596822343771682650413728628679307759169517484805334249 ((List.range 173).map (Nat.testBit 6734599544820800647082579709156632154574537158033408)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_56 : Nat.Prime 26392895616152717735916629880184841413777611122332925953 := by
  apply lucas_primality _ 5 mod_56_1
  intro q hq hd
  change q ∣ (2^169) * (3^2) * (3919^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 3919 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 26392895616152717735916629880184841413777611122332925953)^6734599544820800647082579709156632154574537158033408 ≠ 1
    rw [mod_56_3919]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 26392895616152717735916629880184841413777611122332925953)^8797631872050905911972209960061613804592537040777641984 ≠ 1
      rw [mod_56_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 26392895616152717735916629880184841413777611122332925953)^13196447808076358867958314940092420706888805561166462976 ≠ 1
      rw [mod_56_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_57_1 : (5 : ZMod 269060721014680627452243224540225767839561908537750716417)^269060721014680627452243224540225767839561908537750716416 = 1 :=
  powBits_cert 269060721014680627452243224540225767839561908537750716417 5 269060721014680627452243224540225767839561908537750716416 1 ((List.range 188).map (Nat.testBit 269060721014680627452243224540225767839561908537750716416)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_57_2 : (5 : ZMod 269060721014680627452243224540225767839561908537750716417)^134530360507340313726121612270112883919780954268875358208 = 269060721014680627452243224540225767839561908537750716416 :=
  powBits_cert 269060721014680627452243224540225767839561908537750716417 5 134530360507340313726121612270112883919780954268875358208 269060721014680627452243224540225767839561908537750716416 ((List.range 187).map (Nat.testBit 134530360507340313726121612270112883919780954268875358208)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_57_3 : (5 : ZMod 269060721014680627452243224540225767839561908537750716417)^89686907004893542484081074846741922613187302845916905472 = 125580328135402144414133611791684810618465005712253246703 :=
  powBits_cert 269060721014680627452243224540225767839561908537750716417 5 89686907004893542484081074846741922613187302845916905472 125580328135402144414133611791684810618465005712253246703 ((List.range 186).map (Nat.testBit 89686907004893542484081074846741922613187302845916905472)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_57_11 : (5 : ZMod 269060721014680627452243224540225767839561908537750716417)^24460065546789147950203929503656887985414718957977337856 = 64389563744461845315022324321901368324679066691329050213 :=
  powBits_cert 269060721014680627452243224540225767839561908537750716417 5 24460065546789147950203929503656887985414718957977337856 64389563744461845315022324321901368324679066691329050213 ((List.range 184).map (Nat.testBit 24460065546789147950203929503656887985414718957977337856)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_57_227 : (5 : ZMod 269060721014680627452243224540225767839561908537750716417)^1185289519888460913886534028811567259205118539813879808 = 80932126809380743093205972477841287673185470218724211957 :=
  powBits_cert 269060721014680627452243224540225767839561908537750716417 5 1185289519888460913886534028811567259205118539813879808 80932126809380743093205972477841287673185470218724211957 ((List.range 180).map (Nat.testBit 1185289519888460913886534028811567259205118539813879808)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_57 : Nat.Prime 269060721014680627452243224540225767839561908537750716417 := by
  apply lucas_primality _ 5 mod_57_1
  intro q hq hd
  change q ∣ (2^173) * (3^2) * (11^1) * (227^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 227 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 269060721014680627452243224540225767839561908537750716417)^1185289519888460913886534028811567259205118539813879808 ≠ 1
    rw [mod_57_227]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 269060721014680627452243224540225767839561908537750716417)^24460065546789147950203929503656887985414718957977337856 ≠ 1
      rw [mod_57_11]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 269060721014680627452243224540225767839561908537750716417)^89686907004893542484081074846741922613187302845916905472 ≠ 1
        rw [mod_57_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 269060721014680627452243224540225767839561908537750716417)^134530360507340313726121612270112883919780954268875358208 ≠ 1
        rw [mod_57_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_58_1 : (3 : ZMod 2718934432409999188888649816232239174711571716339119685633)^2718934432409999188888649816232239174711571716339119685632 = 1 :=
  powBits_cert 2718934432409999188888649816232239174711571716339119685633 3 2718934432409999188888649816232239174711571716339119685632 1 ((List.range 191).map (Nat.testBit 2718934432409999188888649816232239174711571716339119685632)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_58_2 : (3 : ZMod 2718934432409999188888649816232239174711571716339119685633)^1359467216204999594444324908116119587355785858169559842816 = 2718934432409999188888649816232239174711571716339119685632 :=
  powBits_cert 2718934432409999188888649816232239174711571716339119685633 3 1359467216204999594444324908116119587355785858169559842816 2718934432409999188888649816232239174711571716339119685632 ((List.range 190).map (Nat.testBit 1359467216204999594444324908116119587355785858169559842816)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_58_28387 : (3 : ZMod 2718934432409999188888649816232239174711571716339119685633)^95780971304118053647396689196894323976171195136475136 = 26990751238002231291180856127065234372259173485617273303 :=
  powBits_cert 2718934432409999188888649816232239174711571716339119685633 3 95780971304118053647396689196894323976171195136475136 26990751238002231291180856127065234372259173485617273303 ((List.range 177).map (Nat.testBit 95780971304118053647396689196894323976171195136475136)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_58 : Nat.Prime 2718934432409999188888649816232239174711571716339119685633 := by
  apply lucas_primality _ 3 mod_58_1
  intro q hq hd
  change q ∣ (2^176) * (28387^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 28387 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 2718934432409999188888649816232239174711571716339119685633)^95780971304118053647396689196894323976171195136475136 ≠ 1
    rw [mod_58_28387]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 2718934432409999188888649816232239174711571716339119685633)^1359467216204999594444324908116119587355785858169559842816 ≠ 1
    rw [mod_58_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_59_1 : (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^27757325483933411947015560529259975088294412350550494412800 = 1 :=
  powBits_cert 27757325483933411947015560529259975088294412350550494412801 11 27757325483933411947015560529259975088294412350550494412800 1 ((List.range 195).map (Nat.testBit 27757325483933411947015560529259975088294412350550494412800)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_59_2 : (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^13878662741966705973507780264629987544147206175275247206400 = 27757325483933411947015560529259975088294412350550494412800 :=
  powBits_cert 27757325483933411947015560529259975088294412350550494412801 11 13878662741966705973507780264629987544147206175275247206400 27757325483933411947015560529259975088294412350550494412800 ((List.range 194).map (Nat.testBit 13878662741966705973507780264629987544147206175275247206400)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_59_3 : (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^9252441827977803982338520176419991696098137450183498137600 = 3360310183392431550534630879392823635355901408502516361536 :=
  powBits_cert 27757325483933411947015560529259975088294412350550494412801 11 9252441827977803982338520176419991696098137450183498137600 3360310183392431550534630879392823635355901408502516361536 ((List.range 193).map (Nat.testBit 9252441827977803982338520176419991696098137450183498137600)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_59_5 : (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^5551465096786682389403112105851995017658882470110098882560 = 2802444585733817002849956338254503934921746265773736672904 :=
  powBits_cert 27757325483933411947015560529259975088294412350550494412801 11 5551465096786682389403112105851995017658882470110098882560 2802444585733817002849956338254503934921746265773736672904 ((List.range 192).map (Nat.testBit 5551465096786682389403112105851995017658882470110098882560)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_59_7 : (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^3965332211990487421002222932751425012613487478650070630400 = 5909779266709672633221623283158397142227349302803615651029 :=
  powBits_cert 27757325483933411947015560529259975088294412350550494412801 11 3965332211990487421002222932751425012613487478650070630400 5909779266709672633221623283158397142227349302803615651029 ((List.range 192).map (Nat.testBit 3965332211990487421002222932751425012613487478650070630400)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_59_23 : (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^1206840238431887475957198283880868482099757058719586713600 = 16013978797911813425960412612325569253413202794127739158638 :=
  powBits_cert 27757325483933411947015560529259975088294412350550494412801 11 1206840238431887475957198283880868482099757058719586713600 16013978797911813425960412612325569253413202794127739158638 ((List.range 190).map (Nat.testBit 1206840238431887475957198283880868482099757058719586713600)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_59 : Nat.Prime 27757325483933411947015560529259975088294412350550494412801 := by
  apply lucas_primality _ 11 mod_59_1
  intro q hq hd
  change q ∣ (2^179) * (3^2) * (5^2) * (7^1) * (23^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^1206840238431887475957198283880868482099757058719586713600 ≠ 1
    rw [mod_59_23]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^3965332211990487421002222932751425012613487478650070630400 ≠ 1
      rw [mod_59_7]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^5551465096786682389403112105851995017658882470110098882560 ≠ 1
        rw [mod_59_5]
        decide
      case inl =>
        rcases hq.dvd_mul.mp hd with hd | hd
        case inr =>
          have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^9252441827977803982338520176419991696098137450183498137600 ≠ 1
          rw [mod_59_3]
          decide
        case inl =>
          have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (11 : ZMod 27757325483933411947015560529259975088294412350550494412801)^13878662741966705973507780264629987544147206175275247206400 ≠ 1
          rw [mod_59_2]
          decide


set_option maxRecDepth 4096 in
private theorem mod_60_1 : (7 : ZMod 281807540018746570385799718128616055157282699700098236940289)^281807540018746570385799718128616055157282699700098236940288 = 1 :=
  powBits_cert 281807540018746570385799718128616055157282699700098236940289 7 281807540018746570385799718128616055157282699700098236940288 1 ((List.range 198).map (Nat.testBit 281807540018746570385799718128616055157282699700098236940288)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_60_2 : (7 : ZMod 281807540018746570385799718128616055157282699700098236940289)^140903770009373285192899859064308027578641349850049118470144 = 281807540018746570385799718128616055157282699700098236940288 :=
  powBits_cert 281807540018746570385799718128616055157282699700098236940289 7 140903770009373285192899859064308027578641349850049118470144 281807540018746570385799718128616055157282699700098236940288 ((List.range 197).map (Nat.testBit 140903770009373285192899859064308027578641349850049118470144)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_60_3 : (7 : ZMod 281807540018746570385799718128616055157282699700098236940289)^93935846672915523461933239376205351719094233233366078980096 = 45786601438092034689343765865822351281798940571999358422176 :=
  powBits_cert 281807540018746570385799718128616055157282699700098236940289 7 93935846672915523461933239376205351719094233233366078980096 45786601438092034689343765865822351281798940571999358422176 ((List.range 196).map (Nat.testBit 93935846672915523461933239376205351719094233233366078980096)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_60_1277 : (7 : ZMod 281807540018746570385799718128616055157282699700098236940289)^220679357884687995603601971909644522441098433594438713344 = 124281926206989059220950351218510438910816179801044112979833 :=
  powBits_cert 281807540018746570385799718128616055157282699700098236940289 7 220679357884687995603601971909644522441098433594438713344 124281926206989059220950351218510438910816179801044112979833 ((List.range 188).map (Nat.testBit 220679357884687995603601971909644522441098433594438713344)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_60 : Nat.Prime 281807540018746570385799718128616055157282699700098236940289 := by
  apply lucas_primality _ 7 mod_60_1
  intro q hq hd
  change q ∣ (2^184) * (3^2) * (1277^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 1277 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 281807540018746570385799718128616055157282699700098236940289)^220679357884687995603601971909644522441098433594438713344 ≠ 1
    rw [mod_60_1277]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 281807540018746570385799718128616055157282699700098236940289)^93935846672915523461933239376205351719094233233366078980096 ≠ 1
      rw [mod_60_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 281807540018746570385799718128616055157282699700098236940289)^140903770009373285192899859064308027578641349850049118470144 ≠ 1
      rw [mod_60_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_61_1 : (29 : ZMod 2830286324657085106281396490398494215147901110326541311541249)^2830286324657085106281396490398494215147901110326541311541248 = 1 :=
  powBits_cert 2830286324657085106281396490398494215147901110326541311541249 29 2830286324657085106281396490398494215147901110326541311541248 1 ((List.range 201).map (Nat.testBit 2830286324657085106281396490398494215147901110326541311541248)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_61_2 : (29 : ZMod 2830286324657085106281396490398494215147901110326541311541249)^1415143162328542553140698245199247107573950555163270655770624 = 2830286324657085106281396490398494215147901110326541311541248 :=
  powBits_cert 2830286324657085106281396490398494215147901110326541311541249 29 1415143162328542553140698245199247107573950555163270655770624 2830286324657085106281396490398494215147901110326541311541248 ((List.range 200).map (Nat.testBit 1415143162328542553140698245199247107573950555163270655770624)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_61_3 : (29 : ZMod 2830286324657085106281396490398494215147901110326541311541249)^943428774885695035427132163466164738382633703442180437180416 = 428196031582587119490321313930288390069505041398695769799181 :=
  powBits_cert 2830286324657085106281396490398494215147901110326541311541249 29 943428774885695035427132163466164738382633703442180437180416 428196031582587119490321313930288390069505041398695769799181 ((List.range 200).map (Nat.testBit 943428774885695035427132163466164738382633703442180437180416)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_61_9619 : (29 : ZMod 2830286324657085106281396490398494215147901110326541311541249)^294239143846250660804802629212859363254797911459251617792 = 1266196494936523293980249634215987690454805354178826569331086 :=
  powBits_cert 2830286324657085106281396490398494215147901110326541311541249 29 294239143846250660804802629212859363254797911459251617792 1266196494936523293980249634215987690454805354178826569331086 ((List.range 188).map (Nat.testBit 294239143846250660804802629212859363254797911459251617792)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_61 : Nat.Prime 2830286324657085106281396490398494215147901110326541311541249 := by
  apply lucas_primality _ 29 mod_61_1
  intro q hq hd
  change q ∣ (2^186) * (3^1) * (9619^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 9619 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (29 : ZMod 2830286324657085106281396490398494215147901110326541311541249)^294239143846250660804802629212859363254797911459251617792 ≠ 1
    rw [mod_61_9619]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (29 : ZMod 2830286324657085106281396490398494215147901110326541311541249)^943428774885695035427132163466164738382633703442180437180416 ≠ 1
      rw [mod_61_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (29 : ZMod 2830286324657085106281396490398494215147901110326541311541249)^1415143162328542553140698245199247107573950555163270655770624 ≠ 1
      rw [mod_61_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_62_1 : (7 : ZMod 29335642641471190882238822132522078516503351772487386293862401)^29335642641471190882238822132522078516503351772487386293862400 = 1 :=
  powBits_cert 29335642641471190882238822132522078516503351772487386293862401 7 29335642641471190882238822132522078516503351772487386293862400 1 ((List.range 205).map (Nat.testBit 29335642641471190882238822132522078516503351772487386293862400)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_62_2 : (7 : ZMod 29335642641471190882238822132522078516503351772487386293862401)^14667821320735595441119411066261039258251675886243693146931200 = 29335642641471190882238822132522078516503351772487386293862400 :=
  powBits_cert 29335642641471190882238822132522078516503351772487386293862401 7 14667821320735595441119411066261039258251675886243693146931200 29335642641471190882238822132522078516503351772487386293862400 ((List.range 204).map (Nat.testBit 14667821320735595441119411066261039258251675886243693146931200)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_62_3 : (7 : ZMod 29335642641471190882238822132522078516503351772487386293862401)^9778547547157063627412940710840692838834450590829128764620800 = 6045201291436538530514178538503207666805284757339779161687255 :=
  powBits_cert 29335642641471190882238822132522078516503351772487386293862401 7 9778547547157063627412940710840692838834450590829128764620800 6045201291436538530514178538503207666805284757339779161687255 ((List.range 203).map (Nat.testBit 9778547547157063627412940710840692838834450590829128764620800)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_62_5 : (7 : ZMod 29335642641471190882238822132522078516503351772487386293862401)^5867128528294238176447764426504415703300670354497477258772480 = 13976097673610365919421527446757737644860476974371257900421263 :=
  powBits_cert 29335642641471190882238822132522078516503351772487386293862401 7 5867128528294238176447764426504415703300670354497477258772480 13976097673610365919421527446757737644860476974371257900421263 ((List.range 202).map (Nat.testBit 5867128528294238176447764426504415703300670354497477258772480)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_62_997 : (7 : ZMod 29335642641471190882238822132522078516503351772487386293862401)^29423914384625066080480262921285936325479791145925161779200 = 5191924403000342040224369818422412500838036701869116454191864 :=
  powBits_cert 29335642641471190882238822132522078516503351772487386293862401 7 29423914384625066080480262921285936325479791145925161779200 5191924403000342040224369818422412500838036701869116454191864 ((List.range 195).map (Nat.testBit 29423914384625066080480262921285936325479791145925161779200)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_62 : Nat.Prime 29335642641471190882238822132522078516503351772487386293862401 := by
  apply lucas_primality _ 7 mod_62_1
  intro q hq hd
  change q ∣ (2^188) * (3^1) * (5^2) * (997^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 997 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 29335642641471190882238822132522078516503351772487386293862401)^29423914384625066080480262921285936325479791145925161779200 ≠ 1
    rw [mod_62_997]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 29335642641471190882238822132522078516503351772487386293862401)^5867128528294238176447764426504415703300670354497477258772480 ≠ 1
      rw [mod_62_5]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 29335642641471190882238822132522078516503351772487386293862401)^9778547547157063627412940710840692838834450590829128764620800 ≠ 1
        rw [mod_62_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 29335642641471190882238822132522078516503351772487386293862401)^14667821320735595441119411066261039258251675886243693146931200 ≠ 1
        rw [mod_62_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_63_1 : (5 : ZMod 307684695763448931000938890157370184718089156821293579718623233)^307684695763448931000938890157370184718089156821293579718623232 = 1 :=
  powBits_cert 307684695763448931000938890157370184718089156821293579718623233 5 307684695763448931000938890157370184718089156821293579718623232 1 ((List.range 208).map (Nat.testBit 307684695763448931000938890157370184718089156821293579718623232)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_63_2 : (5 : ZMod 307684695763448931000938890157370184718089156821293579718623233)^153842347881724465500469445078685092359044578410646789859311616 = 307684695763448931000938890157370184718089156821293579718623232 :=
  powBits_cert 307684695763448931000938890157370184718089156821293579718623233 5 153842347881724465500469445078685092359044578410646789859311616 307684695763448931000938890157370184718089156821293579718623232 ((List.range 207).map (Nat.testBit 153842347881724465500469445078685092359044578410646789859311616)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_63_3 : (5 : ZMod 307684695763448931000938890157370184718089156821293579718623233)^102561565254482977000312963385790061572696385607097859906207744 = 122164793579327313824089439038670757059092202509236771636899313 :=
  powBits_cert 307684695763448931000938890157370184718089156821293579718623233 5 102561565254482977000312963385790061572696385607097859906207744 122164793579327313824089439038670757059092202509236771636899313 ((List.range 206).map (Nat.testBit 102561565254482977000312963385790061572696385607097859906207744)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_63_16339 : (5 : ZMod 307684695763448931000938890157370184718089156821293579718623233)^18831305206160042291507368269622999248307066333392103538688 = 46601427178269700629671676555333241947194148446125465089746858 :=
  powBits_cert 307684695763448931000938890157370184718089156821293579718623233 5 18831305206160042291507368269622999248307066333392103538688 46601427178269700629671676555333241947194148446125465089746858 ((List.range 194).map (Nat.testBit 18831305206160042291507368269622999248307066333392103538688)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_63 : Nat.Prime 307684695763448931000938890157370184718089156821293579718623233 := by
  apply lucas_primality _ 5 mod_63_1
  intro q hq hd
  change q ∣ (2^192) * (3^1) * (16339^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 16339 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 307684695763448931000938890157370184718089156821293579718623233)^18831305206160042291507368269622999248307066333392103538688 ≠ 1
    rw [mod_63_16339]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 307684695763448931000938890157370184718089156821293579718623233)^102561565254482977000312963385790061572696385607097859906207744 ≠ 1
      rw [mod_63_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 307684695763448931000938890157370184718089156821293579718623233)^153842347881724465500469445078685092359044578410646789859311616 ≠ 1
      rw [mod_63_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_64_1 : (11 : ZMod 3118464142140103003473620185449568675519650184809732346006732801)^3118464142140103003473620185449568675519650184809732346006732800 = 1 :=
  powBits_cert 3118464142140103003473620185449568675519650184809732346006732801 11 3118464142140103003473620185449568675519650184809732346006732800 1 ((List.range 211).map (Nat.testBit 3118464142140103003473620185449568675519650184809732346006732800)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_64_2 : (11 : ZMod 3118464142140103003473620185449568675519650184809732346006732801)^1559232071070051501736810092724784337759825092404866173003366400 = 3118464142140103003473620185449568675519650184809732346006732800 :=
  powBits_cert 3118464142140103003473620185449568675519650184809732346006732801 11 1559232071070051501736810092724784337759825092404866173003366400 3118464142140103003473620185449568675519650184809732346006732800 ((List.range 210).map (Nat.testBit 1559232071070051501736810092724784337759825092404866173003366400)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_64_3 : (11 : ZMod 3118464142140103003473620185449568675519650184809732346006732801)^1039488047380034334491206728483189558506550061603244115335577600 = 2498094718462395399886147423823789188265033880727707909973618982 :=
  powBits_cert 3118464142140103003473620185449568675519650184809732346006732801 11 1039488047380034334491206728483189558506550061603244115335577600 2498094718462395399886147423823789188265033880727707909973618982 ((List.range 210).map (Nat.testBit 1039488047380034334491206728483189558506550061603244115335577600)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_64_5 : (11 : ZMod 3118464142140103003473620185449568675519650184809732346006732801)^623692828428020600694724037089913735103930036961946469201346560 = 1676838868902146894098515337976736569911702038486127738124506181 :=
  powBits_cert 3118464142140103003473620185449568675519650184809732346006732801 11 623692828428020600694724037089913735103930036961946469201346560 1676838868902146894098515337976736569911702038486127738124506181 ((List.range 209).map (Nat.testBit 623692828428020600694724037089913735103930036961946469201346560)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_64_23 : (11 : ZMod 3118464142140103003473620185449568675519650184809732346006732801)^135585397484352304498853051541285594587810877600423145478553600 = 330022134588378242584354460573459391870806609639445428280357904 :=
  powBits_cert 3118464142140103003473620185449568675519650184809732346006732801 11 135585397484352304498853051541285594587810877600423145478553600 330022134588378242584354460573459391870806609639445428280357904 ((List.range 207).map (Nat.testBit 135585397484352304498853051541285594587810877600423145478553600)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_64 : Nat.Prime 3118464142140103003473620185449568675519650184809732346006732801 := by
  apply lucas_primality _ 11 mod_64_1
  intro q hq hd
  change q ∣ (2^197) * (3^3) * (5^2) * (23^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (11 : ZMod 3118464142140103003473620185449568675519650184809732346006732801)^135585397484352304498853051541285594587810877600423145478553600 ≠ 1
    rw [mod_64_23]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 3118464142140103003473620185449568675519650184809732346006732801)^623692828428020600694724037089913735103930036961946469201346560 ≠ 1
      rw [mod_64_5]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (11 : ZMod 3118464142140103003473620185449568675519650184809732346006732801)^1039488047380034334491206728483189558506550061603244115335577600 ≠ 1
        rw [mod_64_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (11 : ZMod 3118464142140103003473620185449568675519650184809732346006732801)^1559232071070051501736810092724784337759825092404866173003366400 ≠ 1
        rw [mod_64_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_65_1 : (11 : ZMod 31317213810052396732468413727113832669904583595084403868979691521)^31317213810052396732468413727113832669904583595084403868979691520 = 1 :=
  powBits_cert 31317213810052396732468413727113832669904583595084403868979691521 11 31317213810052396732468413727113832669904583595084403868979691520 1 ((List.range 215).map (Nat.testBit 31317213810052396732468413727113832669904583595084403868979691520)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_65_2 : (11 : ZMod 31317213810052396732468413727113832669904583595084403868979691521)^15658606905026198366234206863556916334952291797542201934489845760 = 31317213810052396732468413727113832669904583595084403868979691520 :=
  powBits_cert 31317213810052396732468413727113832669904583595084403868979691521 11 15658606905026198366234206863556916334952291797542201934489845760 31317213810052396732468413727113832669904583595084403868979691520 ((List.range 214).map (Nat.testBit 15658606905026198366234206863556916334952291797542201934489845760)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_65_3 : (11 : ZMod 31317213810052396732468413727113832669904583595084403868979691521)^10439071270017465577489471242371277556634861198361467956326563840 = 17266035635540973548615350176738080046738159633703290170162534495 :=
  powBits_cert 31317213810052396732468413727113832669904583595084403868979691521 11 10439071270017465577489471242371277556634861198361467956326563840 17266035635540973548615350176738080046738159633703290170162534495 ((List.range 213).map (Nat.testBit 10439071270017465577489471242371277556634861198361467956326563840)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_65_5 : (11 : ZMod 31317213810052396732468413727113832669904583595084403868979691521)^6263442762010479346493682745422766533980916719016880773795938304 = 9553783970405126982572279396194289637986995034718092048855201499 :=
  powBits_cert 31317213810052396732468413727113832669904583595084403868979691521 11 6263442762010479346493682745422766533980916719016880773795938304 9553783970405126982572279396194289637986995034718092048855201499 ((List.range 212).map (Nat.testBit 6263442762010479346493682745422766533980916719016880773795938304)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_65_5197 : (11 : ZMod 31317213810052396732468413727113832669904583595084403868979691521)^6026017665971213533282357846279359759458261226685473132380160 = 19553808722546971712686620472535196264731740488266183531023834758 :=
  powBits_cert 31317213810052396732468413727113832669904583595084403868979691521 11 6026017665971213533282357846279359759458261226685473132380160 19553808722546971712686620472535196264731740488266183531023834758 ((List.range 202).map (Nat.testBit 6026017665971213533282357846279359759458261226685473132380160)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_65 : Nat.Prime 31317213810052396732468413727113832669904583595084403868979691521 := by
  apply lucas_primality _ 11 mod_65_1
  intro q hq hd
  change q ∣ (2^198) * (3^1) * (5^1) * (5197^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 5197 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (11 : ZMod 31317213810052396732468413727113832669904583595084403868979691521)^6026017665971213533282357846279359759458261226685473132380160 ≠ 1
    rw [mod_65_5197]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 31317213810052396732468413727113832669904583595084403868979691521)^6263442762010479346493682745422766533980916719016880773795938304 ≠ 1
      rw [mod_65_5]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (11 : ZMod 31317213810052396732468413727113832669904583595084403868979691521)^10439071270017465577489471242371277556634861198361467956326563840 ≠ 1
        rw [mod_65_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (11 : ZMod 31317213810052396732468413727113832669904583595084403868979691521)^15658606905026198366234206863556916334952291797542201934489845760 ≠ 1
        rw [mod_65_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_66_1 : (3 : ZMod 317158147919308392703165974241190580534602160476922256317761978369)^317158147919308392703165974241190580534602160476922256317761978368 = 1 :=
  powBits_cert 317158147919308392703165974241190580534602160476922256317761978369 3 317158147919308392703165974241190580534602160476922256317761978368 1 ((List.range 218).map (Nat.testBit 317158147919308392703165974241190580534602160476922256317761978368)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_66_2 : (3 : ZMod 317158147919308392703165974241190580534602160476922256317761978369)^158579073959654196351582987120595290267301080238461128158880989184 = 317158147919308392703165974241190580534602160476922256317761978368 :=
  powBits_cert 317158147919308392703165974241190580534602160476922256317761978369 3 158579073959654196351582987120595290267301080238461128158880989184 317158147919308392703165974241190580534602160476922256317761978368 ((List.range 217).map (Nat.testBit 158579073959654196351582987120595290267301080238461128158880989184)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_66_24671 : (3 : ZMod 317158147919308392703165974241190580534602160476922256317761978369)^12855504354071922204335696738729300820177623950262342682411008 = 177432817484804919139248023940370881187559998401832565186290935519 :=
  powBits_cert 317158147919308392703165974241190580534602160476922256317761978369 3 12855504354071922204335696738729300820177623950262342682411008 177432817484804919139248023940370881187559998401832565186290935519 ((List.range 204).map (Nat.testBit 12855504354071922204335696738729300820177623950262342682411008)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_66 : Nat.Prime 317158147919308392703165974241190580534602160476922256317761978369 := by
  apply lucas_primality _ 3 mod_66_1
  intro q hq hd
  change q ∣ (2^203) * (24671^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 24671 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 317158147919308392703165974241190580534602160476922256317761978369)^12855504354071922204335696738729300820177623950262342682411008 ≠ 1
    rw [mod_66_24671]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 317158147919308392703165974241190580534602160476922256317761978369)^158579073959654196351582987120595290267301080238461128158880989184 ≠ 1
    rw [mod_66_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_67_1 : (3 : ZMod 3315743105019646462631080245640016184743493479747464474018176827393)^3315743105019646462631080245640016184743493479747464474018176827392 = 1 :=
  powBits_cert 3315743105019646462631080245640016184743493479747464474018176827393 3 3315743105019646462631080245640016184743493479747464474018176827392 1 ((List.range 221).map (Nat.testBit 3315743105019646462631080245640016184743493479747464474018176827392)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_67_2 : (3 : ZMod 3315743105019646462631080245640016184743493479747464474018176827393)^1657871552509823231315540122820008092371746739873732237009088413696 = 3315743105019646462631080245640016184743493479747464474018176827392 :=
  powBits_cert 3315743105019646462631080245640016184743493479747464474018176827393 3 1657871552509823231315540122820008092371746739873732237009088413696 3315743105019646462631080245640016184743493479747464474018176827392 ((List.range 220).map (Nat.testBit 1657871552509823231315540122820008092371746739873732237009088413696)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_67_17 : (3 : ZMod 3315743105019646462631080245640016184743493479747464474018176827393)^195043712059979203684181190920000952043734910573380263177539813376 = 2470023374491116528063235277674529674759395409341982249585009370467 :=
  powBits_cert 3315743105019646462631080245640016184743493479747464474018176827393 3 195043712059979203684181190920000952043734910573380263177539813376 2470023374491116528063235277674529674759395409341982249585009370467 ((List.range 217).map (Nat.testBit 195043712059979203684181190920000952043734910573380263177539813376)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_67_3793 : (3 : ZMod 3315743105019646462631080245640016184743493479747464474018176827393)^874174296076890709894827378233592455772078428617839302403948544 = 2998937083776023168716703683024418310143926062403826552447296340777 :=
  powBits_cert 3315743105019646462631080245640016184743493479747464474018176827393 3 874174296076890709894827378233592455772078428617839302403948544 2998937083776023168716703683024418310143926062403826552447296340777 ((List.range 210).map (Nat.testBit 874174296076890709894827378233592455772078428617839302403948544)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_67 : Nat.Prime 3315743105019646462631080245640016184743493479747464474018176827393 := by
  apply lucas_primality _ 3 mod_67_1
  intro q hq hd
  change q ∣ (2^205) * (17^1) * (3793^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 3793 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 3315743105019646462631080245640016184743493479747464474018176827393)^874174296076890709894827378233592455772078428617839302403948544 ≠ 1
    rw [mod_67_3793]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 3315743105019646462631080245640016184743493479747464474018176827393)^195043712059979203684181190920000952043734910573380263177539813376 ≠ 1
      rw [mod_67_17]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 3315743105019646462631080245640016184743493479747464474018176827393)^1657871552509823231315540122820008092371746739873732237009088413696 ≠ 1
      rw [mod_67_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_68_1 : (3 : ZMod 33714331498814860296202624839121915158965029467000009425183813140481)^33714331498814860296202624839121915158965029467000009425183813140480 = 1 :=
  powBits_cert 33714331498814860296202624839121915158965029467000009425183813140481 3 33714331498814860296202624839121915158965029467000009425183813140480 1 ((List.range 225).map (Nat.testBit 33714331498814860296202624839121915158965029467000009425183813140480)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_68_2 : (3 : ZMod 33714331498814860296202624839121915158965029467000009425183813140481)^16857165749407430148101312419560957579482514733500004712591906570240 = 33714331498814860296202624839121915158965029467000009425183813140480 :=
  powBits_cert 33714331498814860296202624839121915158965029467000009425183813140481 3 16857165749407430148101312419560957579482514733500004712591906570240 33714331498814860296202624839121915158965029467000009425183813140480 ((List.range 224).map (Nat.testBit 16857165749407430148101312419560957579482514733500004712591906570240)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_68_5 : (3 : ZMod 33714331498814860296202624839121915158965029467000009425183813140481)^6742866299762972059240524967824383031793005893400001885036762628096 = 3552905567316676687497240465427625716507743778990551529871028764273 :=
  powBits_cert 33714331498814860296202624839121915158965029467000009425183813140481 3 6742866299762972059240524967824383031793005893400001885036762628096 3552905567316676687497240465427625716507743778990551529871028764273 ((List.range 223).map (Nat.testBit 6742866299762972059240524967824383031793005893400001885036762628096)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_68_37 : (3 : ZMod 33714331498814860296202624839121915158965029467000009425183813140481)^911198148616617845843314184841132842134189985594594849329292247040 = 30168799735232807311816095996829186631566311430056896387730851991773 :=
  powBits_cert 33714331498814860296202624839121915158965029467000009425183813140481 3 911198148616617845843314184841132842134189985594594849329292247040 30168799735232807311816095996829186631566311430056896387730851991773 ((List.range 220).map (Nat.testBit 911198148616617845843314184841132842134189985594594849329292247040)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_68_443 : (3 : ZMod 33714331498814860296202624839121915158965029467000009425183813140481)^76104585776105779449667324693277460855451533785553068679873167360 = 23941498873977200311124148273159558759230382408786774073632636956304 :=
  powBits_cert 33714331498814860296202624839121915158965029467000009425183813140481 3 76104585776105779449667324693277460855451533785553068679873167360 23941498873977200311124148273159558759230382408786774073632636956304 ((List.range 216).map (Nat.testBit 76104585776105779449667324693277460855451533785553068679873167360)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_68 : Nat.Prime 33714331498814860296202624839121915158965029467000009425183813140481 := by
  apply lucas_primality _ 3 mod_68_1
  intro q hq hd
  change q ∣ (2^208) * (5^1) * (37^1) * (443^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 443 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 33714331498814860296202624839121915158965029467000009425183813140481)^76104585776105779449667324693277460855451533785553068679873167360 ≠ 1
    rw [mod_68_443]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 33714331498814860296202624839121915158965029467000009425183813140481)^911198148616617845843314184841132842134189985594594849329292247040 ≠ 1
      rw [mod_68_37]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 33714331498814860296202624839121915158965029467000009425183813140481)^6742866299762972059240524967824383031793005893400001885036762628096 ≠ 1
        rw [mod_68_5]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 33714331498814860296202624839121915158965029467000009425183813140481)^16857165749407430148101312419560957579482514733500004712591906570240 ≠ 1
        rw [mod_68_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_69_1 : (3 : ZMod 347319937922901601729733655300745085787716024631010968916717603913729)^347319937922901601729733655300745085787716024631010968916717603913728 = 1 :=
  powBits_cert 347319937922901601729733655300745085787716024631010968916717603913729 3 347319937922901601729733655300745085787716024631010968916717603913728 1 ((List.range 228).map (Nat.testBit 347319937922901601729733655300745085787716024631010968916717603913728)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_69_2 : (3 : ZMod 347319937922901601729733655300745085787716024631010968916717603913729)^173659968961450800864866827650372542893858012315505484458358801956864 = 347319937922901601729733655300745085787716024631010968916717603913728 :=
  powBits_cert 347319937922901601729733655300745085787716024631010968916717603913729 3 173659968961450800864866827650372542893858012315505484458358801956864 347319937922901601729733655300745085787716024631010968916717603913728 ((List.range 227).map (Nat.testBit 173659968961450800864866827650372542893858012315505484458358801956864)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_69_17 : (3 : ZMod 347319937922901601729733655300745085787716024631010968916717603913729)^20430584583700094219396097370632063869865648507706527583336329641984 = 113068774054000027122341100938406308262509164361773060611669710004381 :=
  powBits_cert 347319937922901601729733655300745085787716024631010968916717603913729 3 20430584583700094219396097370632063869865648507706527583336329641984 113068774054000027122341100938406308262509164361773060611669710004381 ((List.range 224).map (Nat.testBit 20430584583700094219396097370632063869865648507706527583336329641984)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_69_97 : (3 : ZMod 347319937922901601729733655300745085787716024631010968916717603913729)^3580617916730944347729212941244794698842433243618669782646573236224 = 84198299374824693454318735996982868991198697930107389191284202010993 :=
  powBits_cert 347319937922901601729733655300745085787716024631010968916717603913729 3 3580617916730944347729212941244794698842433243618669782646573236224 84198299374824693454318735996982868991198697930107389191284202010993 ((List.range 222).map (Nat.testBit 3580617916730944347729212941244794698842433243618669782646573236224)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_69 : Nat.Prime 347319937922901601729733655300745085787716024631010968916717603913729 := by
  apply lucas_primality _ 3 mod_69_1
  intro q hq hd
  change q ∣ (2^217) * (17^1) * (97^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 347319937922901601729733655300745085787716024631010968916717603913729)^3580617916730944347729212941244794698842433243618669782646573236224 ≠ 1
    rw [mod_69_97]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 347319937922901601729733655300745085787716024631010968916717603913729)^20430584583700094219396097370632063869865648507706527583336329641984 ≠ 1
      rw [mod_69_17]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 347319937922901601729733655300745085787716024631010968916717603913729)^173659968961450800864866827650372542893858012315505484458358801956864 ≠ 1
      rw [mod_69_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_70_1 : (5 : ZMod 3491734342562682082156170125879776853965285783100606332747934771183617)^3491734342562682082156170125879776853965285783100606332747934771183616 = 1 :=
  powBits_cert 3491734342562682082156170125879776853965285783100606332747934771183617 5 3491734342562682082156170125879776853965285783100606332747934771183616 1 ((List.range 232).map (Nat.testBit 3491734342562682082156170125879776853965285783100606332747934771183616)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_70_2 : (5 : ZMod 3491734342562682082156170125879776853965285783100606332747934771183617)^1745867171281341041078085062939888426982642891550303166373967385591808 = 3491734342562682082156170125879776853965285783100606332747934771183616 :=
  powBits_cert 3491734342562682082156170125879776853965285783100606332747934771183617 5 1745867171281341041078085062939888426982642891550303166373967385591808 3491734342562682082156170125879776853965285783100606332747934771183616 ((List.range 231).map (Nat.testBit 1745867171281341041078085062939888426982642891550303166373967385591808)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_70_3 : (5 : ZMod 3491734342562682082156170125879776853965285783100606332747934771183617)^1163911447520894027385390041959925617988428594366868777582644923727872 = 1765714384525041110297749406210610211542335774505573616655412933827940 :=
  powBits_cert 3491734342562682082156170125879776853965285783100606332747934771183617 5 1163911447520894027385390041959925617988428594366868777582644923727872 1765714384525041110297749406210610211542335774505573616655412933827940 ((List.range 230).map (Nat.testBit 1163911447520894027385390041959925617988428594366868777582644923727872)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_70_307 : (5 : ZMod 3491734342562682082156170125879776853965285783100606332747934771183617)^11373727500204176163375146989836406690440670303259304015465585573888 = 3161777087356662571324399627148162238938429347768181802821472208461536 :=
  powBits_cert 3491734342562682082156170125879776853965285783100606332747934771183617 5 11373727500204176163375146989836406690440670303259304015465585573888 3161777087356662571324399627148162238938429347768181802821472208461536 ((List.range 223).map (Nat.testBit 11373727500204176163375146989836406690440670303259304015465585573888)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_70 : Nat.Prime 3491734342562682082156170125879776853965285783100606332747934771183617 := by
  apply lucas_primality _ 5 mod_70_1
  intro q hq hd
  change q ∣ (2^218) * (3^3) * (307^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 307 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 3491734342562682082156170125879776853965285783100606332747934771183617)^11373727500204176163375146989836406690440670303259304015465585573888 ≠ 1
    rw [mod_70_307]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 3491734342562682082156170125879776853965285783100606332747934771183617)^1163911447520894027385390041959925617988428594366868777582644923727872 ≠ 1
      rw [mod_70_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 3491734342562682082156170125879776853965285783100606332747934771183617)^1745867171281341041078085062939888426982642891550303166373967385591808 ≠ 1
      rw [mod_70_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_71_1 : (3 : ZMod 35310790147300550471065123010223961274796249907422514807125453523910657)^35310790147300550471065123010223961274796249907422514807125453523910656 = 1 :=
  powBits_cert 35310790147300550471065123010223961274796249907422514807125453523910657 3 35310790147300550471065123010223961274796249907422514807125453523910656 1 ((List.range 235).map (Nat.testBit 35310790147300550471065123010223961274796249907422514807125453523910656)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_71_2 : (3 : ZMod 35310790147300550471065123010223961274796249907422514807125453523910657)^17655395073650275235532561505111980637398124953711257403562726761955328 = 35310790147300550471065123010223961274796249907422514807125453523910656 :=
  powBits_cert 35310790147300550471065123010223961274796249907422514807125453523910657 3 17655395073650275235532561505111980637398124953711257403562726761955328 35310790147300550471065123010223961274796249907422514807125453523910656 ((List.range 234).map (Nat.testBit 17655395073650275235532561505111980637398124953711257403562726761955328)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_71_13 : (3 : ZMod 35310790147300550471065123010223961274796249907422514807125453523910657)^2716214626715426959312701770017227790368942300570962677471188732608512 = 24886823600551829324121064243875462422243315927715388630566506878773048 :=
  powBits_cert 35310790147300550471065123010223961274796249907422514807125453523910657 3 2716214626715426959312701770017227790368942300570962677471188732608512 24886823600551829324121064243875462422243315927715388630566506878773048 ((List.range 231).map (Nat.testBit 2716214626715426959312701770017227790368942300570962677471188732608512)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_71_31 : (3 : ZMod 35310790147300550471065123010223961274796249907422514807125453523910657)^1139057746687114531324681387426579395961169351852339187326627533029376 = 24816303383761888316835584742948755123946255147308408793808359102048543 :=
  powBits_cert 35310790147300550471065123010223961274796249907422514807125453523910657 3 1139057746687114531324681387426579395961169351852339187326627533029376 24816303383761888316835584742948755123946255147308408793808359102048543 ((List.range 230).map (Nat.testBit 1139057746687114531324681387426579395961169351852339187326627533029376)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_71 : Nat.Prime 35310790147300550471065123010223961274796249907422514807125453523910657 := by
  apply lucas_primality _ 3 mod_71_1
  intro q hq hd
  change q ∣ (2^222) * (13^2) * (31^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 35310790147300550471065123010223961274796249907422514807125453523910657)^1139057746687114531324681387426579395961169351852339187326627533029376 ≠ 1
    rw [mod_71_31]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 35310790147300550471065123010223961274796249907422514807125453523910657)^2716214626715426959312701770017227790368942300570962677471188732608512 ≠ 1
      rw [mod_71_13]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 35310790147300550471065123010223961274796249907422514807125453523910657)^17655395073650275235532561505111980637398124953711257403562726761955328 ≠ 1
      rw [mod_71_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_72_1 : (5 : ZMod 359430008966452329742500645140145716140930409441310912318073331842547713)^359430008966452329742500645140145716140930409441310912318073331842547712 = 1 :=
  powBits_cert 359430008966452329742500645140145716140930409441310912318073331842547713 5 359430008966452329742500645140145716140930409441310912318073331842547712 1 ((List.range 238).map (Nat.testBit 359430008966452329742500645140145716140930409441310912318073331842547712)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_72_2 : (5 : ZMod 359430008966452329742500645140145716140930409441310912318073331842547713)^179715004483226164871250322570072858070465204720655456159036665921273856 = 359430008966452329742500645140145716140930409441310912318073331842547712 :=
  powBits_cert 359430008966452329742500645140145716140930409441310912318073331842547713 5 179715004483226164871250322570072858070465204720655456159036665921273856 359430008966452329742500645140145716140930409441310912318073331842547712 ((List.range 237).map (Nat.testBit 179715004483226164871250322570072858070465204720655456159036665921273856)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_72_3 : (5 : ZMod 359430008966452329742500645140145716140930409441310912318073331842547713)^119810002988817443247500215046715238713643469813770304106024443947515904 = 184710985290716000897213983070895197098261883478183542548192572244662004 :=
  powBits_cert 359430008966452329742500645140145716140930409441310912318073331842547713 5 119810002988817443247500215046715238713643469813770304106024443947515904 184710985290716000897213983070895197098261883478183542548192572244662004 ((List.range 237).map (Nat.testBit 119810002988817443247500215046715238713643469813770304106024443947515904)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_72_11 : (5 : ZMod 359430008966452329742500645140145716140930409441310912318073331842547713)^32675455360586575431136422285467792376448219040119173847097575622049792 = 214728635199549294375718962833830106283999059843901947036962428329493718 :=
  powBits_cert 359430008966452329742500645140145716140930409441310912318073331842547713 5 32675455360586575431136422285467792376448219040119173847097575622049792 214728635199549294375718962833830106283999059843901947036962428329493718 ((List.range 235).map (Nat.testBit 32675455360586575431136422285467792376448219040119173847097575622049792)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_72_101 : (5 : ZMod 359430008966452329742500645140145716140930409441310912318073331842547713)^3558712960063884452896045991486591248920103063775355567505676552896512 = 304512065501651576493672084106762093758959895004700876359160548388647105 :=
  powBits_cert 359430008966452329742500645140145716140930409441310912318073331842547713 5 3558712960063884452896045991486591248920103063775355567505676552896512 304512065501651576493672084106762093758959895004700876359160548388647105 ((List.range 232).map (Nat.testBit 3558712960063884452896045991486591248920103063775355567505676552896512)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_72 : Nat.Prime 359430008966452329742500645140145716140930409441310912318073331842547713 := by
  apply lucas_primality _ 5 mod_72_1
  intro q hq hd
  change q ∣ (2^226) * (3^1) * (11^1) * (101^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 101 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 359430008966452329742500645140145716140930409441310912318073331842547713)^3558712960063884452896045991486591248920103063775355567505676552896512 ≠ 1
    rw [mod_72_101]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 359430008966452329742500645140145716140930409441310912318073331842547713)^32675455360586575431136422285467792376448219040119173847097575622049792 ≠ 1
      rw [mod_72_11]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 359430008966452329742500645140145716140930409441310912318073331842547713)^119810002988817443247500215046715238713643469813770304106024443947515904 ≠ 1
        rw [mod_72_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 359430008966452329742500645140145716140930409441310912318073331842547713)^179715004483226164871250322570072858070465204720655456159036665921273856 ≠ 1
        rw [mod_72_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_73_1 : (13 : ZMod 3670003619905882293968431429765808284340877195951603050707672256005275649)^3670003619905882293968431429765808284340877195951603050707672256005275648 = 1 :=
  powBits_cert 3670003619905882293968431429765808284340877195951603050707672256005275649 13 3670003619905882293968431429765808284340877195951603050707672256005275648 1 ((List.range 242).map (Nat.testBit 3670003619905882293968431429765808284340877195951603050707672256005275648)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_73_2 : (13 : ZMod 3670003619905882293968431429765808284340877195951603050707672256005275649)^1835001809952941146984215714882904142170438597975801525353836128002637824 = 3670003619905882293968431429765808284340877195951603050707672256005275648 :=
  powBits_cert 3670003619905882293968431429765808284340877195951603050707672256005275649 13 1835001809952941146984215714882904142170438597975801525353836128002637824 3670003619905882293968431429765808284340877195951603050707672256005275648 ((List.range 241).map (Nat.testBit 1835001809952941146984215714882904142170438597975801525353836128002637824)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_73_3 : (13 : ZMod 3670003619905882293968431429765808284340877195951603050707672256005275649)^1223334539968627431322810476588602761446959065317201016902557418668425216 = 2978145898436631082883301855626378548806843044864874890056582441181194319 :=
  powBits_cert 3670003619905882293968431429765808284340877195951603050707672256005275649 13 1223334539968627431322810476588602761446959065317201016902557418668425216 2978145898436631082883301855626378548806843044864874890056582441181194319 ((List.range 240).map (Nat.testBit 1223334539968627431322810476588602761446959065317201016902557418668425216)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_73_709 : (13 : ZMod 3670003619905882293968431429765808284340877195951603050707672256005275649)^5176309760092922840576066896707769089338331729127789916371893167849472 = 2746452901189132395528036072381126589736267372647503737559942224681584344 :=
  powBits_cert 3670003619905882293968431429765808284340877195951603050707672256005275649 13 5176309760092922840576066896707769089338331729127789916371893167849472 2746452901189132395528036072381126589736267372647503737559942224681584344 ((List.range 232).map (Nat.testBit 5176309760092922840576066896707769089338331729127789916371893167849472)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_73 : Nat.Prime 3670003619905882293968431429765808284340877195951603050707672256005275649 := by
  apply lucas_primality _ 13 mod_73_1
  intro q hq hd
  change q ∣ (2^230) * (3^1) * (709^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 709 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (13 : ZMod 3670003619905882293968431429765808284340877195951603050707672256005275649)^5176309760092922840576066896707769089338331729127789916371893167849472 ≠ 1
    rw [mod_73_709]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (13 : ZMod 3670003619905882293968431429765808284340877195951603050707672256005275649)^1223334539968627431322810476588602761446959065317201016902557418668425216 ≠ 1
      rw [mod_73_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (13 : ZMod 3670003619905882293968431429765808284340877195951603050707672256005275649)^1835001809952941146984215714882904142170438597975801525353836128002637824 ≠ 1
      rw [mod_73_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_74_1 : (5 : ZMod 37391073552031228138901219228368570016835439245354590460912370297960660993)^37391073552031228138901219228368570016835439245354590460912370297960660992 = 1 :=
  powBits_cert 37391073552031228138901219228368570016835439245354590460912370297960660993 5 37391073552031228138901219228368570016835439245354590460912370297960660992 1 ((List.range 245).map (Nat.testBit 37391073552031228138901219228368570016835439245354590460912370297960660992)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_74_2 : (5 : ZMod 37391073552031228138901219228368570016835439245354590460912370297960660993)^18695536776015614069450609614184285008417719622677295230456185148980330496 = 37391073552031228138901219228368570016835439245354590460912370297960660992 :=
  powBits_cert 37391073552031228138901219228368570016835439245354590460912370297960660993 5 18695536776015614069450609614184285008417719622677295230456185148980330496 37391073552031228138901219228368570016835439245354590460912370297960660992 ((List.range 244).map (Nat.testBit 18695536776015614069450609614184285008417719622677295230456185148980330496)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_74_3 : (5 : ZMod 37391073552031228138901219228368570016835439245354590460912370297960660993)^12463691184010409379633739742789523338945146415118196820304123432653553664 = 33531027921889979613321777267488763217280680202671035681058179669149906799 :=
  powBits_cert 37391073552031228138901219228368570016835439245354590460912370297960660993 5 12463691184010409379633739742789523338945146415118196820304123432653553664 33531027921889979613321777267488763217280680202671035681058179669149906799 ((List.range 243).map (Nat.testBit 12463691184010409379633739742789523338945146415118196820304123432653553664)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_74_14447 : (5 : ZMod 37391073552031228138901219228368570016835439245354590460912370297960660993)^2588154880046461420288033448353884544669165864563894958185946583924736 = 30888157068899224435876559976062202748172566546612102309031875065636373011 :=
  powBits_cert 37391073552031228138901219228368570016835439245354590460912370297960660993 5 2588154880046461420288033448353884544669165864563894958185946583924736 30888157068899224435876559976062202748172566546612102309031875065636373011 ((List.range 231).map (Nat.testBit 2588154880046461420288033448353884544669165864563894958185946583924736)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_74 : Nat.Prime 37391073552031228138901219228368570016835439245354590460912370297960660993 := by
  apply lucas_primality _ 5 mod_74_1
  intro q hq hd
  change q ∣ (2^229) * (3^1) * (14447^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 14447 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 37391073552031228138901219228368570016835439245354590460912370297960660993)^2588154880046461420288033448353884544669165864563894958185946583924736 ≠ 1
    rw [mod_74_14447]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 37391073552031228138901219228368570016835439245354590460912370297960660993)^12463691184010409379633739742789523338945146415118196820304123432653553664 ≠ 1
      rw [mod_74_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 37391073552031228138901219228368570016835439245354590460912370297960660993)^18695536776015614069450609614184285008417719622677295230456185148980330496 ≠ 1
      rw [mod_74_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_75_1 : (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^379216453024407527300602660852811163484926182475901889273404893476652318720 = 1 :=
  powBits_cert 379216453024407527300602660852811163484926182475901889273404893476652318721 7 379216453024407527300602660852811163484926182475901889273404893476652318720 1 ((List.range 248).map (Nat.testBit 379216453024407527300602660852811163484926182475901889273404893476652318720)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_75_2 : (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^189608226512203763650301330426405581742463091237950944636702446738326159360 = 379216453024407527300602660852811163484926182475901889273404893476652318720 :=
  powBits_cert 379216453024407527300602660852811163484926182475901889273404893476652318721 7 189608226512203763650301330426405581742463091237950944636702446738326159360 379216453024407527300602660852811163484926182475901889273404893476652318720 ((List.range 247).map (Nat.testBit 189608226512203763650301330426405581742463091237950944636702446738326159360)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_75_3 : (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^126405484341469175766867553617603721161642060825300629757801631158884106240 = 40756748079982538019067212927321299420982615311391050090082708107450846738 :=
  powBits_cert 379216453024407527300602660852811163484926182475901889273404893476652318721 7 126405484341469175766867553617603721161642060825300629757801631158884106240 40756748079982538019067212927321299420982615311391050090082708107450846738 ((List.range 247).map (Nat.testBit 126405484341469175766867553617603721161642060825300629757801631158884106240)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_75_5 : (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^75843290604881505460120532170562232696985236495180377854680978695330463744 = 87547950912275768143755979712800076872775867069769172190109239390254065534 :=
  powBits_cert 379216453024407527300602660852811163484926182475901889273404893476652318721 7 75843290604881505460120532170562232696985236495180377854680978695330463744 87547950912275768143755979712800076872775867069769172190109239390254065534 ((List.range 246).map (Nat.testBit 75843290604881505460120532170562232696985236495180377854680978695330463744)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_75_11 : (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^34474223002218866118236605532073742134993289315991080843036808497877483520 = 226876436511815372618677476675260790817829056705136939142691928973060310678 :=
  powBits_cert 379216453024407527300602660852811163484926182475901889273404893476652318721 7 34474223002218866118236605532073742134993289315991080843036808497877483520 226876436511815372618677476675260790817829056705136939142691928973060310678 ((List.range 245).map (Nat.testBit 34474223002218866118236605532073742134993289315991080843036808497877483520)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_75_37 : (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^10249093324983987224340612455481382796889896823673024034416348472341954560 = 221629036037564598645048753443179674014556759008110191619515523321617031376 :=
  powBits_cert 379216453024407527300602660852811163484926182475901889273404893476652318721 7 10249093324983987224340612455481382796889896823673024034416348472341954560 221629036037564598645048753443179674014556759008110191619515523321617031376 ((List.range 243).map (Nat.testBit 10249093324983987224340612455481382796889896823673024034416348472341954560)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_75 : Nat.Prime 379216453024407527300602660852811163484926182475901889273404893476652318721 := by
  apply lucas_primality _ 7 mod_75_1
  intro q hq hd
  change q ∣ (2^232) * (3^3) * (5^1) * (11^1) * (37^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^10249093324983987224340612455481382796889896823673024034416348472341954560 ≠ 1
    rw [mod_75_37]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^34474223002218866118236605532073742134993289315991080843036808497877483520 ≠ 1
      rw [mod_75_11]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^75843290604881505460120532170562232696985236495180377854680978695330463744 ≠ 1
        rw [mod_75_5]
        decide
      case inl =>
        rcases hq.dvd_mul.mp hd with hd | hd
        case inr =>
          have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^126405484341469175766867553617603721161642060825300629757801631158884106240 ≠ 1
          rw [mod_75_3]
          decide
        case inl =>
          have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (7 : ZMod 379216453024407527300602660852811163484926182475901889273404893476652318721)^189608226512203763650301330426405581742463091237950944636702446738326159360 ≠ 1
          rw [mod_75_2]
          decide


set_option maxRecDepth 4096 in
private theorem mod_76_1 : (7 : ZMod 3834941554101483187360547225362504638603553798168530948602946259905631223809)^3834941554101483187360547225362504638603553798168530948602946259905631223808 = 1 :=
  powBits_cert 3834941554101483187360547225362504638603553798168530948602946259905631223809 7 3834941554101483187360547225362504638603553798168530948602946259905631223808 1 ((List.range 252).map (Nat.testBit 3834941554101483187360547225362504638603553798168530948602946259905631223808)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_76_2 : (7 : ZMod 3834941554101483187360547225362504638603553798168530948602946259905631223809)^1917470777050741593680273612681252319301776899084265474301473129952815611904 = 3834941554101483187360547225362504638603553798168530948602946259905631223808 :=
  powBits_cert 3834941554101483187360547225362504638603553798168530948602946259905631223809 7 1917470777050741593680273612681252319301776899084265474301473129952815611904 3834941554101483187360547225362504638603553798168530948602946259905631223808 ((List.range 251).map (Nat.testBit 1917470777050741593680273612681252319301776899084265474301473129952815611904)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_76_3 : (7 : ZMod 3834941554101483187360547225362504638603553798168530948602946259905631223809)^1278313851367161062453515741787501546201184599389510316200982086635210407936 = 2174286460638702390004093393270888231147479804731771357425886484756439557610 :=
  powBits_cert 3834941554101483187360547225362504638603553798168530948602946259905631223809 7 1278313851367161062453515741787501546201184599389510316200982086635210407936 2174286460638702390004093393270888231147479804731771357425886484756439557610 ((List.range 250).map (Nat.testBit 1278313851367161062453515741787501546201184599389510316200982086635210407936)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_76_1447 : (7 : ZMod 3834941554101483187360547225362504638603553798168530948602946259905631223809)^2650270597167576494374946251114377773741225845313428437182409301938929664 = 884842413125849397975053054752291764966081867550113597686577545329311535473 :=
  powBits_cert 3834941554101483187360547225362504638603553798168530948602946259905631223809 7 2650270597167576494374946251114377773741225845313428437182409301938929664 884842413125849397975053054752291764966081867550113597686577545329311535473 ((List.range 241).map (Nat.testBit 2650270597167576494374946251114377773741225845313428437182409301938929664)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_76 : Nat.Prime 3834941554101483187360547225362504638603553798168530948602946259905631223809 := by
  apply lucas_primality _ 7 mod_76_1
  intro q hq hd
  change q ∣ (2^239) * (3^1) * (1447^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 1447 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 3834941554101483187360547225362504638603553798168530948602946259905631223809)^2650270597167576494374946251114377773741225845313428437182409301938929664 ≠ 1
    rw [mod_76_1447]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 3834941554101483187360547225362504638603553798168530948602946259905631223809)^1278313851367161062453515741787501546201184599389510316200982086635210407936 ≠ 1
      rw [mod_76_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 3834941554101483187360547225362504638603553798168530948602946259905631223809)^1917470777050741593680273612681252319301776899084265474301473129952815611904 ≠ 1
      rw [mod_76_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_77_1 : (5 : ZMod 38900671825225687784435461073856836962973712957510502600963403733859609608193)^38900671825225687784435461073856836962973712957510502600963403733859609608192 = 1 :=
  powBits_cert 38900671825225687784435461073856836962973712957510502600963403733859609608193 5 38900671825225687784435461073856836962973712957510502600963403733859609608192 1 ((List.range 255).map (Nat.testBit 38900671825225687784435461073856836962973712957510502600963403733859609608192)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_77_2 : (5 : ZMod 38900671825225687784435461073856836962973712957510502600963403733859609608193)^19450335912612843892217730536928418481486856478755251300481701866929804804096 = 38900671825225687784435461073856836962973712957510502600963403733859609608192 :=
  powBits_cert 38900671825225687784435461073856836962973712957510502600963403733859609608193 5 19450335912612843892217730536928418481486856478755251300481701866929804804096 38900671825225687784435461073856836962973712957510502600963403733859609608192 ((List.range 254).map (Nat.testBit 19450335912612843892217730536928418481486856478755251300481701866929804804096)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_77_3 : (5 : ZMod 38900671825225687784435461073856836962973712957510502600963403733859609608193)^12966890608408562594811820357952278987657904319170167533654467911286536536064 = 1552428779843413161378000929865176698471629204140832768483516462022276897896 :=
  powBits_cert 38900671825225687784435461073856836962973712957510502600963403733859609608193 5 12966890608408562594811820357952278987657904319170167533654467911286536536064 1552428779843413161378000929865176698471629204140832768483516462022276897896 ((List.range 253).map (Nat.testBit 12966890608408562594811820357952278987657904319170167533654467911286536536064)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_77_41 : (5 : ZMod 38900671825225687784435461073856836962973712957510502600963403733859609608193)^948796873785992384986230757898947242999358852622207380511302530094136819712 = 29689397208141047279646578959339292777717311494660385087526893451135101582593 :=
  powBits_cert 38900671825225687784435461073856836962973712957510502600963403733859609608193 5 948796873785992384986230757898947242999358852622207380511302530094136819712 29689397208141047279646578959339292777717311494660385087526893451135101582593 ((List.range 250).map (Nat.testBit 948796873785992384986230757898947242999358852622207380511302530094136819712)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_77_179 : (5 : ZMod 38900671825225687784435461073856836962973712957510502600963403733859609608193)^217322188967741272538745592591378977446780519315701131848957562758992232448 = 11091844243814927486248435629776689537604730125176290078099780419798230102098 :=
  powBits_cert 38900671825225687784435461073856836962973712957510502600963403733859609608193 5 217322188967741272538745592591378977446780519315701131848957562758992232448 11091844243814927486248435629776689537604730125176290078099780419798230102098 ((List.range 247).map (Nat.testBit 217322188967741272538745592591378977446780519315701131848957562758992232448)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_77 : Nat.Prime 38900671825225687784435461073856836962973712957510502600963403733859609608193 := by
  apply lucas_primality _ 5 mod_77_1
  intro q hq hd
  change q ∣ (2^240) * (3^1) * (41^1) * (179^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 179 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 38900671825225687784435461073856836962973712957510502600963403733859609608193)^217322188967741272538745592591378977446780519315701131848957562758992232448 ≠ 1
    rw [mod_77_179]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 38900671825225687784435461073856836962973712957510502600963403733859609608193)^948796873785992384986230757898947242999358852622207380511302530094136819712 ≠ 1
      rw [mod_77_41]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 38900671825225687784435461073856836962973712957510502600963403733859609608193)^12966890608408562594811820357952278987657904319170167533654467911286536536064 ≠ 1
        rw [mod_77_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 38900671825225687784435461073856836962973712957510502600963403733859609608193)^19450335912612843892217730536928418481486856478755251300481701866929804804096 ≠ 1
        rw [mod_77_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_78_1 : (3 : ZMod 397696072116836971977245267847222042890576695379939320045676096636553200140289)^397696072116836971977245267847222042890576695379939320045676096636553200140288 = 1 :=
  powBits_cert 397696072116836971977245267847222042890576695379939320045676096636553200140289 3 397696072116836971977245267847222042890576695379939320045676096636553200140288 1 ((List.range 258).map (Nat.testBit 397696072116836971977245267847222042890576695379939320045676096636553200140288)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_78_2 : (3 : ZMod 397696072116836971977245267847222042890576695379939320045676096636553200140289)^198848036058418485988622633923611021445288347689969660022838048318276600070144 = 397696072116836971977245267847222042890576695379939320045676096636553200140288 :=
  powBits_cert 397696072116836971977245267847222042890576695379939320045676096636553200140289 3 198848036058418485988622633923611021445288347689969660022838048318276600070144 397696072116836971977245267847222042890576695379939320045676096636553200140288 ((List.range 257).map (Nat.testBit 198848036058418485988622633923611021445288347689969660022838048318276600070144)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_78_3517 : (3 : ZMod 397696072116836971977245267847222042890576695379939320045676096636553200140289)^113078212145816597093331040047546785012958969400039613319782796882727665664 = 138718941224255086896574826539067276697473805193735071233950986010780565159265 :=
  powBits_cert 397696072116836971977245267847222042890576695379939320045676096636553200140289 3 113078212145816597093331040047546785012958969400039613319782796882727665664 138718941224255086896574826539067276697473805193735071233950986010780565159265 ((List.range 247).map (Nat.testBit 113078212145816597093331040047546785012958969400039613319782796882727665664)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_78 : Nat.Prime 397696072116836971977245267847222042890576695379939320045676096636553200140289 := by
  apply lucas_primality _ 3 mod_78_1
  intro q hq hd
  change q ∣ (2^246) * (3517^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 3517 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 397696072116836971977245267847222042890576695379939320045676096636553200140289)^113078212145816597093331040047546785012958969400039613319782796882727665664 ≠ 1
    rw [mod_78_3517]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 397696072116836971977245267847222042890576695379939320045676096636553200140289)^198848036058418485988622633923611021445288347689969660022838048318276600070144 ≠ 1
    rw [mod_78_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_79_1 : (3 : ZMod 4017329642904426244934771859769194631155393305875207342411923424852665778044929)^4017329642904426244934771859769194631155393305875207342411923424852665778044928 = 1 :=
  powBits_cert 4017329642904426244934771859769194631155393305875207342411923424852665778044929 3 4017329642904426244934771859769194631155393305875207342411923424852665778044928 1 ((List.range 262).map (Nat.testBit 4017329642904426244934771859769194631155393305875207342411923424852665778044928)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_79_2 : (3 : ZMod 4017329642904426244934771859769194631155393305875207342411923424852665778044929)^2008664821452213122467385929884597315577696652937603671205961712426332889022464 = 4017329642904426244934771859769194631155393305875207342411923424852665778044928 :=
  powBits_cert 4017329642904426244934771859769194631155393305875207342411923424852665778044929 3 2008664821452213122467385929884597315577696652937603671205961712426332889022464 4017329642904426244934771859769194631155393305875207342411923424852665778044928 ((List.range 261).map (Nat.testBit 2008664821452213122467385929884597315577696652937603671205961712426332889022464)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_79_35527 : (3 : ZMod 4017329642904426244934771859769194631155393305875207342411923424852665778044929)^113078212145816597093331040047546785012958969400039613319782796882727665664 = 1679014422514804438560849181034221008201920029591510999952529404830579019301410 :=
  powBits_cert 4017329642904426244934771859769194631155393305875207342411923424852665778044929 3 113078212145816597093331040047546785012958969400039613319782796882727665664 1679014422514804438560849181034221008201920029591510999952529404830579019301410 ((List.range 247).map (Nat.testBit 113078212145816597093331040047546785012958969400039613319782796882727665664)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_79 : Nat.Prime 4017329642904426244934771859769194631155393305875207342411923424852665778044929 := by
  apply lucas_primality _ 3 mod_79_1
  intro q hq hd
  change q ∣ (2^246) * (35527^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 35527 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 4017329642904426244934771859769194631155393305875207342411923424852665778044929)^113078212145816597093331040047546785012958969400039613319782796882727665664 ≠ 1
    rw [mod_79_35527]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 4017329642904426244934771859769194631155393305875207342411923424852665778044929)^2008664821452213122467385929884597315577696652937603671205961712426332889022464 ≠ 1
    rw [mod_79_2]
    decide


set_option maxRecDepth 4096 in
private theorem mod_80_1 : (5 : ZMod 40900841645990446435046210509357862326327311067871928296218716763670127581331457)^40900841645990446435046210509357862326327311067871928296218716763670127581331456 = 1 :=
  powBits_cert 40900841645990446435046210509357862326327311067871928296218716763670127581331457 5 40900841645990446435046210509357862326327311067871928296218716763670127581331456 1 ((List.range 265).map (Nat.testBit 40900841645990446435046210509357862326327311067871928296218716763670127581331456)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_80_2 : (5 : ZMod 40900841645990446435046210509357862326327311067871928296218716763670127581331457)^20450420822995223217523105254678931163163655533935964148109358381835063790665728 = 40900841645990446435046210509357862326327311067871928296218716763670127581331456 :=
  powBits_cert 40900841645990446435046210509357862326327311067871928296218716763670127581331457 5 20450420822995223217523105254678931163163655533935964148109358381835063790665728 40900841645990446435046210509357862326327311067871928296218716763670127581331456 ((List.range 264).map (Nat.testBit 20450420822995223217523105254678931163163655533935964148109358381835063790665728)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_80_3 : (5 : ZMod 40900841645990446435046210509357862326327311067871928296218716763670127581331457)^13633613881996815478348736836452620775442437022623976098739572254556709193777152 = 32828204708500072030957048231954070907422299234361116928735810447217333194595492 :=
  powBits_cert 40900841645990446435046210509357862326327311067871928296218716763670127581331457 5 13633613881996815478348736836452620775442437022623976098739572254556709193777152 32828204708500072030957048231954070907422299234361116928735810447217333194595492 ((List.range 263).map (Nat.testBit 13633613881996815478348736836452620775442437022623976098739572254556709193777152)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_80_7 : (5 : ZMod 40900841645990446435046210509357862326327311067871928296218716763670127581331457)^5842977377998635205006601501336837475189615866838846899459816680524303940190208 = 19973663637556464778072349495013602853671854436009272241834412961057024594569643 :=
  powBits_cert 40900841645990446435046210509357862326327311067871928296218716763670127581331457 5 5842977377998635205006601501336837475189615866838846899459816680524303940190208 19973663637556464778072349495013602853671854436009272241834412961057024594569643 ((List.range 262).map (Nat.testBit 5842977377998635205006601501336837475189615866838846899459816680524303940190208)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_80_2153 : (5 : ZMod 40900841645990446435046210509357862326327311067871928296218716763670127581331457)^18997139640497188311679614727987859882177106859206655037723509876298247831552 = 2765149488786395589708156774280406691741254206085311215972327168973587110012674 :=
  powBits_cert 40900841645990446435046210509357862326327311067871928296218716763670127581331457 5 18997139640497188311679614727987859882177106859206655037723509876298247831552 2765149488786395589708156774280406691741254206085311215972327168973587110012674 ((List.range 254).map (Nat.testBit 18997139640497188311679614727987859882177106859206655037723509876298247831552)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_80 : Nat.Prime 40900841645990446435046210509357862326327311067871928296218716763670127581331457 := by
  apply lucas_primality _ 5 mod_80_1
  intro q hq hd
  change q ∣ (2^249) * (3^1) * (7^1) * (2153^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 2153 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 40900841645990446435046210509357862326327311067871928296218716763670127581331457)^18997139640497188311679614727987859882177106859206655037723509876298247831552 ≠ 1
    rw [mod_80_2153]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 40900841645990446435046210509357862326327311067871928296218716763670127581331457)^5842977377998635205006601501336837475189615866838846899459816680524303940190208 ≠ 1
      rw [mod_80_7]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 40900841645990446435046210509357862326327311067871928296218716763670127581331457)^13633613881996815478348736836452620775442437022623976098739572254556709193777152 ≠ 1
        rw [mod_80_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (5 : ZMod 40900841645990446435046210509357862326327311067871928296218716763670127581331457)^20450420822995223217523105254678931163163655533935964148109358381835063790665728 ≠ 1
        rw [mod_80_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_81_1 : (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^419131178011197966122257099798635011457633197619410829146574123613643056443555840 = 1 :=
  powBits_cert 419131178011197966122257099798635011457633197619410829146574123613643056443555841 7 419131178011197966122257099798635011457633197619410829146574123613643056443555840 1 ((List.range 268).map (Nat.testBit 419131178011197966122257099798635011457633197619410829146574123613643056443555840)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_81_2 : (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^209565589005598983061128549899317505728816598809705414573287061806821528221777920 = 419131178011197966122257099798635011457633197619410829146574123613643056443555840 :=
  powBits_cert 419131178011197966122257099798635011457633197619410829146574123613643056443555841 7 209565589005598983061128549899317505728816598809705414573287061806821528221777920 419131178011197966122257099798635011457633197619410829146574123613643056443555840 ((List.range 267).map (Nat.testBit 209565589005598983061128549899317505728816598809705414573287061806821528221777920)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_81_3 : (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^139710392670399322040752366599545003819211065873136943048858041204547685481185280 = 369946218880983639785843143869349937759250455784365931424562920190199685037613975 :=
  powBits_cert 419131178011197966122257099798635011457633197619410829146574123613643056443555841 7 139710392670399322040752366599545003819211065873136943048858041204547685481185280 369946218880983639785843143869349937759250455784365931424562920190199685037613975 ((List.range 267).map (Nat.testBit 139710392670399322040752366599545003819211065873136943048858041204547685481185280)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_81_5 : (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^83826235602239593224451419959727002291526639523882165829314824722728611288711168 = 136586854055892454345636006524427176037942784624601338229337585835528011793105212 :=
  powBits_cert 419131178011197966122257099798635011457633197619410829146574123613643056443555841 7 83826235602239593224451419959727002291526639523882165829314824722728611288711168 136586854055892454345636006524427176037942784624601338229337585835528011793105212 ((List.range 266).map (Nat.testBit 83826235602239593224451419959727002291526639523882165829314824722728611288711168)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_81_11 : (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^38102834364654360556568827254421364677966654329037348104234011237603914222141440 = 17086446883151916575520649902676473770012216043109353296870148069429473529582490 :=
  powBits_cert 419131178011197966122257099798635011457633197619410829146574123613643056443555841 7 38102834364654360556568827254421364677966654329037348104234011237603914222141440 17086446883151916575520649902676473770012216043109353296870148069429473529582490 ((List.range 265).map (Nat.testBit 38102834364654360556568827254421364677966654329037348104234011237603914222141440)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_81_13 : (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^32240859847015228163250546138356539342894861355339294549736471047203312034119680 = 18434144906031457122679065119472197899029979430111550939208423695447238758737304 :=
  powBits_cert 419131178011197966122257099798635011457633197619410829146574123613643056443555841 7 32240859847015228163250546138356539342894861355339294549736471047203312034119680 18434144906031457122679065119472197899029979430111550939208423695447238758737304 ((List.range 265).map (Nat.testBit 32240859847015228163250546138356539342894861355339294549736471047203312034119680)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_81 : Nat.Prime 419131178011197966122257099798635011457633197619410829146574123613643056443555841 := by
  apply lucas_primality _ 7 mod_81_1
  intro q hq hd
  change q ∣ (2^252) * (3^4) * (5^1) * (11^1) * (13^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^32240859847015228163250546138356539342894861355339294549736471047203312034119680 ≠ 1
    rw [mod_81_13]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^38102834364654360556568827254421364677966654329037348104234011237603914222141440 ≠ 1
      rw [mod_81_11]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^83826235602239593224451419959727002291526639523882165829314824722728611288711168 ≠ 1
        rw [mod_81_5]
        decide
      case inl =>
        rcases hq.dvd_mul.mp hd with hd | hd
        case inr =>
          have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^139710392670399322040752366599545003819211065873136943048858041204547685481185280 ≠ 1
          rw [mod_81_3]
          decide
        case inl =>
          have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (7 : ZMod 419131178011197966122257099798635011457633197619410829146574123613643056443555841)^209565589005598983061128549899317505728816598809705414573287061806821528221777920 ≠ 1
          rw [mod_81_2]
          decide


set_option maxRecDepth 4096 in
private theorem mod_82_1 : (11 : ZMod 4217842642558479734498996699926465731463212461430623185701281955072243660264308737)^4217842642558479734498996699926465731463212461430623185701281955072243660264308736 = 1 :=
  powBits_cert 4217842642558479734498996699926465731463212461430623185701281955072243660264308737 11 4217842642558479734498996699926465731463212461430623185701281955072243660264308736 1 ((List.range 272).map (Nat.testBit 4217842642558479734498996699926465731463212461430623185701281955072243660264308736)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_82_2 : (11 : ZMod 4217842642558479734498996699926465731463212461430623185701281955072243660264308737)^2108921321279239867249498349963232865731606230715311592850640977536121830132154368 = 4217842642558479734498996699926465731463212461430623185701281955072243660264308736 :=
  powBits_cert 4217842642558479734498996699926465731463212461430623185701281955072243660264308737 11 2108921321279239867249498349963232865731606230715311592850640977536121830132154368 4217842642558479734498996699926465731463212461430623185701281955072243660264308736 ((List.range 271).map (Nat.testBit 2108921321279239867249498349963232865731606230715311592850640977536121830132154368)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_82_3 : (11 : ZMod 4217842642558479734498996699926465731463212461430623185701281955072243660264308737)^1405947547519493244832998899975488577154404153810207728567093985024081220088102912 = 1330923886807656154660951244772273970255999516120749272869587429589617120517840348 :=
  powBits_cert 4217842642558479734498996699926465731463212461430623185701281955072243660264308737 11 1405947547519493244832998899975488577154404153810207728567093985024081220088102912 1330923886807656154660951244772273970255999516120749272869587429589617120517840348 ((List.range 270).map (Nat.testBit 1405947547519493244832998899975488577154404153810207728567093985024081220088102912)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_82_13 : (11 : ZMod 4217842642558479734498996699926465731463212461430623185701281955072243660264308737)^324449434042959979576845899994343517804862497033124860438560150390172589251100672 = 1875099349180704461494718998368431294435030623734087881242379823994561367788569791 :=
  powBits_cert 4217842642558479734498996699926465731463212461430623185701281955072243660264308737 11 324449434042959979576845899994343517804862497033124860438560150390172589251100672 1875099349180704461494718998368431294435030623734087881242379823994561367788569791 ((List.range 268).map (Nat.testBit 324449434042959979576845899994343517804862497033124860438560150390172589251100672)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_82_467 : (11 : ZMod 4217842642558479734498996699926465731463212461430623185701281955072243660264308737)^9031782960510663243038536830677656812555058803919963995077691552617224111915008 = 3708494033731988246563138771910704356104370652960973094219609433479802520892263761 :=
  powBits_cert 4217842642558479734498996699926465731463212461430623185701281955072243660264308737 11 9031782960510663243038536830677656812555058803919963995077691552617224111915008 3708494033731988246563138771910704356104370652960973094219609433479802520892263761 ((List.range 263).map (Nat.testBit 9031782960510663243038536830677656812555058803919963995077691552617224111915008)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_82 : Nat.Prime 4217842642558479734498996699926465731463212461430623185701281955072243660264308737 := by
  apply lucas_primality _ 11 mod_82_1
  intro q hq hd
  change q ∣ (2^257) * (3^1) * (13^1) * (467^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 467 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (11 : ZMod 4217842642558479734498996699926465731463212461430623185701281955072243660264308737)^9031782960510663243038536830677656812555058803919963995077691552617224111915008 ≠ 1
    rw [mod_82_467]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 4217842642558479734498996699926465731463212461430623185701281955072243660264308737)^324449434042959979576845899994343517804862497033124860438560150390172589251100672 ≠ 1
      rw [mod_82_13]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (11 : ZMod 4217842642558479734498996699926465731463212461430623185701281955072243660264308737)^1405947547519493244832998899975488577154404153810207728567093985024081220088102912 ≠ 1
        rw [mod_82_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (11 : ZMod 4217842642558479734498996699926465731463212461430623185701281955072243660264308737)^2108921321279239867249498349963232865731606230715311592850640977536121830132154368 ≠ 1
        rw [mod_82_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_83_1 : (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^43102447297698580584470063459633986819301219091938043558047691071105583377169776640 = 1 :=
  powBits_cert 43102447297698580584470063459633986819301219091938043558047691071105583377169776641 7 43102447297698580584470063459633986819301219091938043558047691071105583377169776640 1 ((List.range 275).map (Nat.testBit 43102447297698580584470063459633986819301219091938043558047691071105583377169776640)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_83_2 : (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^21551223648849290292235031729816993409650609545969021779023845535552791688584888320 = 43102447297698580584470063459633986819301219091938043558047691071105583377169776640 :=
  powBits_cert 43102447297698580584470063459633986819301219091938043558047691071105583377169776641 7 21551223648849290292235031729816993409650609545969021779023845535552791688584888320 43102447297698580584470063459633986819301219091938043558047691071105583377169776640 ((List.range 274).map (Nat.testBit 21551223648849290292235031729816993409650609545969021779023845535552791688584888320)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_83_3 : (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^14367482432566193528156687819877995606433739697312681186015897023701861125723258880 = 36946860609256721606690501723066798779172496446712841217871807579713106162573889058 :=
  powBits_cert 43102447297698580584470063459633986819301219091938043558047691071105583377169776641 7 14367482432566193528156687819877995606433739697312681186015897023701861125723258880 36946860609256721606690501723066798779172496446712841217871807579713106162573889058 ((List.range 273).map (Nat.testBit 14367482432566193528156687819877995606433739697312681186015897023701861125723258880)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_83_5 : (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^8620489459539716116894012691926797363860243818387608711609538214221116675433955328 = 11834658367353170061706465161943013960347053194639918592965526449317934481965271228 :=
  powBits_cert 43102447297698580584470063459633986819301219091938043558047691071105583377169776641 7 8620489459539716116894012691926797363860243818387608711609538214221116675433955328 11834658367353170061706465161943013960347053194639918592965526449317934481965271228 ((List.range 273).map (Nat.testBit 8620489459539716116894012691926797363860243818387608711609538214221116675433955328)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_83_11 : (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^3918404299790780053133642132693998801754656281085276687095244642827780307015434240 = 11812957294561881069626248756605051974545091771600123957998843462140971963772061180 :=
  powBits_cert 43102447297698580584470063459633986819301219091938043558047691071105583377169776641 7 3918404299790780053133642132693998801754656281085276687095244642827780307015434240 11812957294561881069626248756605051974545091771600123957998843462140971963772061180 ((List.range 272).map (Nat.testBit 3918404299790780053133642132693998801754656281085276687095244642827780307015434240)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_83_47 : (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^917073346759544267754682201268808230197898278551873267192504065342671986748293120 = 25602575247251452192150748423839768595370721120087562404996564652545461826547548415 :=
  powBits_cert 43102447297698580584470063459633986819301219091938043558047691071105583377169776641 7 917073346759544267754682201268808230197898278551873267192504065342671986748293120 25602575247251452192150748423839768595370721120087562404996564652545461826547548415 ((List.range 269).map (Nat.testBit 917073346759544267754682201268808230197898278551873267192504065342671986748293120)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_83 : Nat.Prime 43102447297698580584470063459633986819301219091938043558047691071105583377169776641 := by
  apply lucas_primality _ 7 mod_83_1
  intro q hq hd
  change q ∣ (2^260) * (3^2) * (5^1) * (11^1) * (47^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^917073346759544267754682201268808230197898278551873267192504065342671986748293120 ≠ 1
    rw [mod_83_47]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^3918404299790780053133642132693998801754656281085276687095244642827780307015434240 ≠ 1
      rw [mod_83_11]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^8620489459539716116894012691926797363860243818387608711609538214221116675433955328 ≠ 1
        rw [mod_83_5]
        decide
      case inl =>
        rcases hq.dvd_mul.mp hd with hd | hd
        case inr =>
          have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^14367482432566193528156687819877995606433739697312681186015897023701861125723258880 ≠ 1
          rw [mod_83_3]
          decide
        case inl =>
          have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          change (7 : ZMod 43102447297698580584470063459633986819301219091938043558047691071105583377169776641)^21551223648849290292235031729816993409650609545969021779023845535552791688584888320 ≠ 1
          rw [mod_83_2]
          decide


set_option maxRecDepth 4096 in
private theorem mod_84_1 : (3 : ZMod 433288439905753812097622294495229734167359325659563039888576385393578551282417795073)^433288439905753812097622294495229734167359325659563039888576385393578551282417795072 = 1 :=
  powBits_cert 433288439905753812097622294495229734167359325659563039888576385393578551282417795073 3 433288439905753812097622294495229734167359325659563039888576385393578551282417795072 1 ((List.range 278).map (Nat.testBit 433288439905753812097622294495229734167359325659563039888576385393578551282417795072)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_84_2 : (3 : ZMod 433288439905753812097622294495229734167359325659563039888576385393578551282417795073)^216644219952876906048811147247614867083679662829781519944288192696789275641208897536 = 433288439905753812097622294495229734167359325659563039888576385393578551282417795072 :=
  powBits_cert 433288439905753812097622294495229734167359325659563039888576385393578551282417795073 3 216644219952876906048811147247614867083679662829781519944288192696789275641208897536 433288439905753812097622294495229734167359325659563039888576385393578551282417795072 ((List.range 277).map (Nat.testBit 216644219952876906048811147247614867083679662829781519944288192696789275641208897536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_84_47 : (3 : ZMod 433288439905753812097622294495229734167359325659563039888576385393578551282417795073)^9218902976718166214843027542451696471645943099139639146565455008374011729413144576 = 128787704416901516170000261603521353438543906501048905401728591108067133516265601407 :=
  powBits_cert 433288439905753812097622294495229734167359325659563039888576385393578551282417795073 3 9218902976718166214843027542451696471645943099139639146565455008374011729413144576 128787704416901516170000261603521353438543906501048905401728591108067133516265601407 ((List.range 273).map (Nat.testBit 9218902976718166214843027542451696471645943099139639146565455008374011729413144576)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_84_311 : (3 : ZMod 433288439905753812097622294495229734167359325659563039888576385393578551282417795073)^1393210417703388463336406091624532907290544455496987266522753650783210775827709952 = 405263115868604645845497666439366286007836443146578994174309844375131079866041636616 :=
  powBits_cert 433288439905753812097622294495229734167359325659563039888576385393578551282417795073 3 1393210417703388463336406091624532907290544455496987266522753650783210775827709952 405263115868604645845497666439366286007836443146578994174309844375131079866041636616 ((List.range 270).map (Nat.testBit 1393210417703388463336406091624532907290544455496987266522753650783210775827709952)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_84 : Nat.Prime 433288439905753812097622294495229734167359325659563039888576385393578551282417795073 := by
  apply lucas_primality _ 3 mod_84_1
  intro q hq hd
  change q ∣ (2^264) * (47^1) * (311^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 311 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 433288439905753812097622294495229734167359325659563039888576385393578551282417795073)^1393210417703388463336406091624532907290544455496987266522753650783210775827709952 ≠ 1
    rw [mod_84_311]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 433288439905753812097622294495229734167359325659563039888576385393578551282417795073)^9218902976718166214843027542451696471645943099139639146565455008374011729413144576 ≠ 1
      rw [mod_84_47]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 433288439905753812097622294495229734167359325659563039888576385393578551282417795073)^216644219952876906048811147247614867083679662829781519944288192696789275641208897536 ≠ 1
      rw [mod_84_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_85_1 : (11 : ZMod 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081)^4398394931464442131699062465430812612420659283120063204396727376664102445049268142080 = 1 :=
  powBits_cert 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081 11 4398394931464442131699062465430812612420659283120063204396727376664102445049268142080 1 ((List.range 282).map (Nat.testBit 4398394931464442131699062465430812612420659283120063204396727376664102445049268142080)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_85_2 : (11 : ZMod 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081)^2199197465732221065849531232715406306210329641560031602198363688332051222524634071040 = 4398394931464442131699062465430812612420659283120063204396727376664102445049268142080 :=
  powBits_cert 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081 11 2199197465732221065849531232715406306210329641560031602198363688332051222524634071040 4398394931464442131699062465430812612420659283120063204396727376664102445049268142080 ((List.range 281).map (Nat.testBit 2199197465732221065849531232715406306210329641560031602198363688332051222524634071040)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_85_3 : (11 : ZMod 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081)^1466131643821480710566354155143604204140219761040021068132242458888034148349756047360 = 1825535970096806168557496402816444139390851648334861511536681980144923892849525070283 :=
  powBits_cert 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081 11 1466131643821480710566354155143604204140219761040021068132242458888034148349756047360 1825535970096806168557496402816444139390851648334861511536681980144923892849525070283 ((List.range 280).map (Nat.testBit 1466131643821480710566354155143604204140219761040021068132242458888034148349756047360)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_85_5 : (11 : ZMod 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081)^879678986292888426339812493086162522484131856624012640879345475332820489009853628416 = 394073361384426016863425036479489806027605416679647632794570971988317325754238657122 :=
  powBits_cert 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081 11 879678986292888426339812493086162522484131856624012640879345475332820489009853628416 394073361384426016863425036479489806027605416679647632794570971988317325754238657122 ((List.range 279).map (Nat.testBit 879678986292888426339812493086162522484131856624012640879345475332820489009853628416)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_85_2473 : (11 : ZMod 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081)^1778566490685176761706050329733446264626226964464239063646068490361545671269416960 = 3619840623974039916488065717641767810340497540461300636409363708093600206496102449015 :=
  powBits_cert 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081 11 1778566490685176761706050329733446264626226964464239063646068490361545671269416960 3619840623974039916488065717641767810340497540461300636409363708093600206496102449015 ((List.range 270).map (Nat.testBit 1778566490685176761706050329733446264626226964464239063646068490361545671269416960)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_85 : Nat.Prime 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081 := by
  apply lucas_primality _ 11 mod_85_1
  intro q hq hd
  change q ∣ (2^266) * (3^1) * (5^1) * (2473^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 2473 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (11 : ZMod 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081)^1778566490685176761706050329733446264626226964464239063646068490361545671269416960 ≠ 1
    rw [mod_85_2473]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081)^879678986292888426339812493086162522484131856624012640879345475332820489009853628416 ≠ 1
      rw [mod_85_5]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (11 : ZMod 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081)^1466131643821480710566354155143604204140219761040021068132242458888034148349756047360 ≠ 1
        rw [mod_85_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (11 : ZMod 4398394931464442131699062465430812612420659283120063204396727376664102445049268142081)^2199197465732221065849531232715406306210329641560031602198363688332051222524634071040 ≠ 1
        rw [mod_85_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_86_1 : (3 : ZMod 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121)^44355076855700728201266620489779171911425265524452169928581420058296466980564233093120 = 1 :=
  powBits_cert 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121 3 44355076855700728201266620489779171911425265524452169928581420058296466980564233093120 1 ((List.range 285).map (Nat.testBit 44355076855700728201266620489779171911425265524452169928581420058296466980564233093120)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_86_2 : (3 : ZMod 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121)^22177538427850364100633310244889585955712632762226084964290710029148233490282116546560 = 44355076855700728201266620489779171911425265524452169928581420058296466980564233093120 :=
  powBits_cert 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121 3 22177538427850364100633310244889585955712632762226084964290710029148233490282116546560 44355076855700728201266620489779171911425265524452169928581420058296466980564233093120 ((List.range 284).map (Nat.testBit 22177538427850364100633310244889585955712632762226084964290710029148233490282116546560)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_86_5 : (3 : ZMod 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121)^8871015371140145640253324097955834382285053104890433985716284011659293396112846618624 = 39610978732295744666696988680253370438541753769656444736181589694836590344664069921384 :=
  powBits_cert 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121 3 8871015371140145640253324097955834382285053104890433985716284011659293396112846618624 39610978732295744666696988680253370438541753769656444736181589694836590344664069921384 ((List.range 283).map (Nat.testBit 8871015371140145640253324097955834382285053104890433985716284011659293396112846618624)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_86_7 : (3 : ZMod 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121)^6336439550814389743038088641397024558775037932064595704083060008328066711509176156160 = 27198081976958868497884031283865794237550658426588338059608063906256219764543562663513 :=
  powBits_cert 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121 3 6336439550814389743038088641397024558775037932064595704083060008328066711509176156160 27198081976958868497884031283865794237550658426588338059608063906256219764543562663513 ((List.range 282).map (Nat.testBit 6336439550814389743038088641397024558775037932064595704083060008328066711509176156160)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_86_167 : (3 : ZMod 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121)^265599262608986396414770182573527975517516560026659700171146227893990820242899599360 = 41997341839081541868883326654253436442863952937392256505766621438619501043011564225023 :=
  powBits_cert 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121 3 265599262608986396414770182573527975517516560026659700171146227893990820242899599360 41997341839081541868883326654253436442863952937392256505766621438619501043011564225023 ((List.range 278).map (Nat.testBit 265599262608986396414770182573527975517516560026659700171146227893990820242899599360)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_86 : Nat.Prime 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121 := by
  apply lucas_primality _ 3 mod_86_1
  intro q hq hd
  change q ∣ (2^272) * (5^1) * (7^1) * (167^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 167 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121)^265599262608986396414770182573527975517516560026659700171146227893990820242899599360 ≠ 1
    rw [mod_86_167]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121)^6336439550814389743038088641397024558775037932064595704083060008328066711509176156160 ≠ 1
      rw [mod_86_7]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121)^8871015371140145640253324097955834382285053104890433985716284011659293396112846618624 ≠ 1
        rw [mod_86_5]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 44355076855700728201266620489779171911425265524452169928581420058296466980564233093121)^22177538427850364100633310244889585955712632762226084964290710029148233490282116546560 ≠ 1
        rw [mod_86_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_87_1 : (3 : ZMod 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449)^449435689361386394881799184228813746114647915024540973499606312003872952122738577768448 = 1 :=
  powBits_cert 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449 3 449435689361386394881799184228813746114647915024540973499606312003872952122738577768448 1 ((List.range 288).map (Nat.testBit 449435689361386394881799184228813746114647915024540973499606312003872952122738577768448)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_87_2 : (3 : ZMod 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449)^224717844680693197440899592114406873057323957512270486749803156001936476061369288884224 = 449435689361386394881799184228813746114647915024540973499606312003872952122738577768448 :=
  powBits_cert 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449 3 224717844680693197440899592114406873057323957512270486749803156001936476061369288884224 449435689361386394881799184228813746114647915024540973499606312003872952122738577768448 ((List.range 287).map (Nat.testBit 224717844680693197440899592114406873057323957512270486749803156001936476061369288884224)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_87_31 : (3 : ZMod 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449)^14497925463270528867154812394477862777891868226598095919342139096899127487830276702208 = 420444177235029559828331332288900959677235001945545100417834849274674003077849324552421 :=
  powBits_cert 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449 3 14497925463270528867154812394477862777891868226598095919342139096899127487830276702208 420444177235029559828331332288900959677235001945545100417834849274674003077849324552421 ((List.range 283).map (Nat.testBit 14497925463270528867154812394477862777891868226598095919342139096899127487830276702208)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_87_3821 : (3 : ZMod 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449)^117622530583979689840826795139705246300614476583235010075793329495910220393284108288 = 396503805358362613187595092276577470021494599526408277149924753269757152292283497158739 :=
  powBits_cert 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449 3 117622530583979689840826795139705246300614476583235010075793329495910220393284108288 396503805358362613187595092276577470021494599526408277149924753269757152292283497158739 ((List.range 276).map (Nat.testBit 117622530583979689840826795139705246300614476583235010075793329495910220393284108288)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_87 : Nat.Prime 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449 := by
  apply lucas_primality _ 3 mod_87_1
  intro q hq hd
  change q ∣ (2^271) * (31^1) * (3821^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 3821 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449)^117622530583979689840826795139705246300614476583235010075793329495910220393284108288 ≠ 1
    rw [mod_87_3821]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449)^14497925463270528867154812394477862777891868226598095919342139096899127487830276702208 ≠ 1
      rw [mod_87_31]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 449435689361386394881799184228813746114647915024540973499606312003872952122738577768449)^224717844680693197440899592114406873057323957512270486749803156001936476061369288884224 ≠ 1
      rw [mod_87_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_88_1 : (13 : ZMod 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289)^4570796361392730233706162700832798812500420416221082396705319004426620079293292282380288 = 1 :=
  powBits_cert 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289 13 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380288 1 ((List.range 292).map (Nat.testBit 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380288)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_88_2 : (13 : ZMod 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289)^2285398180696365116853081350416399406250210208110541198352659502213310039646646141190144 = 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380288 :=
  powBits_cert 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289 13 2285398180696365116853081350416399406250210208110541198352659502213310039646646141190144 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380288 ((List.range 291).map (Nat.testBit 2285398180696365116853081350416399406250210208110541198352659502213310039646646141190144)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_88_3 : (13 : ZMod 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289)^1523598787130910077902054233610932937500140138740360798901773001475540026431097427460096 = 2342933673421624202707349709943555316717753964828425599691583773333246850747907825193502 :=
  powBits_cert 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289 13 1523598787130910077902054233610932937500140138740360798901773001475540026431097427460096 2342933673421624202707349709943555316717753964828425599691583773333246850747907825193502 ((List.range 290).map (Nat.testBit 1523598787130910077902054233610932937500140138740360798901773001475540026431097427460096)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_88_25097 : (13 : ZMod 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289)^182125208646162100398699553764704897497725641161138080117357413413022276737988296704 = 3627335628357001762547424812269957657292196722979970583197741715119056447749614488511673 :=
  powBits_cert 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289 13 182125208646162100398699553764704897497725641161138080117357413413022276737988296704 3627335628357001762547424812269957657292196722979970583197741715119056447749614488511673 ((List.range 277).map (Nat.testBit 182125208646162100398699553764704897497725641161138080117357413413022276737988296704)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_88 : Nat.Prime 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289 := by
  apply lucas_primality _ 13 mod_88_1
  intro q hq hd
  change q ∣ (2^275) * (3^1) * (25097^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 25097 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (13 : ZMod 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289)^182125208646162100398699553764704897497725641161138080117357413413022276737988296704 ≠ 1
    rw [mod_88_25097]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (13 : ZMod 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289)^1523598787130910077902054233610932937500140138740360798901773001475540026431097427460096 ≠ 1
      rw [mod_88_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (13 : ZMod 4570796361392730233706162700832798812500420416221082396705319004426620079293292282380289)^2285398180696365116853081350416399406250210208110541198352659502213310039646646141190144 ≠ 1
      rw [mod_88_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_89_1 : (5 : ZMod 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057)^46180396405155446825495853650793632629113304475382816146877615174659580578791264465453056 = 1 :=
  powBits_cert 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057 5 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453056 1 ((List.range 295).map (Nat.testBit 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453056)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_89_2 : (5 : ZMod 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057)^23090198202577723412747926825396816314556652237691408073438807587329790289395632232726528 = 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453056 :=
  powBits_cert 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057 5 23090198202577723412747926825396816314556652237691408073438807587329790289395632232726528 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453056 ((List.range 294).map (Nat.testBit 23090198202577723412747926825396816314556652237691408073438807587329790289395632232726528)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_89_3 : (5 : ZMod 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057)^15393465468385148941831951216931210876371101491794272048959205058219860192930421488484352 = 31290980467457388417539911456774942349120886080011504603777206168844216294023410919641754 :=
  powBits_cert 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057 5 15393465468385148941831951216931210876371101491794272048959205058219860192930421488484352 31290980467457388417539911456774942349120886080011504603777206168844216294023410919641754 ((List.range 293).map (Nat.testBit 15393465468385148941831951216931210876371101491794272048959205058219860192930421488484352)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_89_63391 : (5 : ZMod 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057)^728500834584648401594798215058819589990902564644552320469429653652089106951953186816 = 10862137096417346316599239115461504987145273165026670555089251548145072188909883060388633 :=
  powBits_cert 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057 5 728500834584648401594798215058819589990902564644552320469429653652089106951953186816 10862137096417346316599239115461504987145273165026670555089251548145072188909883060388633 ((List.range 279).map (Nat.testBit 728500834584648401594798215058819589990902564644552320469429653652089106951953186816)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_89 : Nat.Prime 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057 := by
  apply lucas_primality _ 5 mod_89_1
  intro q hq hd
  change q ∣ (2^277) * (3^1) * (63391^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 63391 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (5 : ZMod 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057)^728500834584648401594798215058819589990902564644552320469429653652089106951953186816 ≠ 1
    rw [mod_89_63391]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057)^15393465468385148941831951216931210876371101491794272048959205058219860192930421488484352 ≠ 1
      rw [mod_89_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (5 : ZMod 46180396405155446825495853650793632629113304475382816146877615174659580578791264465453057)^23090198202577723412747926825396816314556652237691408073438807587329790289395632232726528 ≠ 1
      rw [mod_89_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_90_1 : (3 : ZMod 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721)^463753917952126043809893946396910433393675360618526746513232658452871230964187372684574720 = 1 :=
  powBits_cert 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721 3 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574720 1 ((List.range 298).map (Nat.testBit 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574720)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_90_2 : (3 : ZMod 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721)^231876958976063021904946973198455216696837680309263373256616329226435615482093686342287360 = 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574720 :=
  powBits_cert 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721 3 231876958976063021904946973198455216696837680309263373256616329226435615482093686342287360 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574720 ((List.range 297).map (Nat.testBit 231876958976063021904946973198455216696837680309263373256616329226435615482093686342287360)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_90_5 : (3 : ZMod 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721)^92750783590425208761978789279382086678735072123705349302646531690574246192837474536914944 = 88732781100636784155993826320360280339791995108547519834054856570340530136700302712615022 :=
  powBits_cert 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721 3 92750783590425208761978789279382086678735072123705349302646531690574246192837474536914944 88732781100636784155993826320360280339791995108547519834054856570340530136700302712615022 ((List.range 296).map (Nat.testBit 92750783590425208761978789279382086678735072123705349302646531690574246192837474536914944)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_90_373 : (3 : ZMod 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721)^1243308091024466605388455620367052100251140376993369293601159942232898742531333438832640 = 56936126580465212233772369174250511723325945809646487535909764553643516273617327941512998 :=
  powBits_cert 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721 3 1243308091024466605388455620367052100251140376993369293601159942232898742531333438832640 56936126580465212233772369174250511723325945809646487535909764553643516273617327941512998 ((List.range 290).map (Nat.testBit 1243308091024466605388455620367052100251140376993369293601159942232898742531333438832640)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_90 : Nat.Prime 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721 := by
  apply lucas_primality _ 3 mod_90_1
  intro q hq hd
  change q ∣ (2^287) * (5^1) * (373^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 373 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721)^1243308091024466605388455620367052100251140376993369293601159942232898742531333438832640 ≠ 1
    rw [mod_90_373]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721)^92750783590425208761978789279382086678735072123705349302646531690574246192837474536914944 ≠ 1
      rw [mod_90_5]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 463753917952126043809893946396910433393675360618526746513232658452871230964187372684574721)^231876958976063021904946973198455216696837680309263373256616329226435615482093686342287360 ≠ 1
      rw [mod_90_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_91_1 : (11 : ZMod 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129)^4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776128 = 1 :=
  powBits_cert 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129 11 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776128 1 ((List.range 302).map (Nat.testBit 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776128)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_91_2 : (11 : ZMod 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129)^2335795139932096508627007896135953486666190856630086683330414176223307911976475310700888064 = 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776128 :=
  powBits_cert 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129 11 2335795139932096508627007896135953486666190856630086683330414176223307911976475310700888064 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776128 ((List.range 301).map (Nat.testBit 2335795139932096508627007896135953486666190856630086683330414176223307911976475310700888064)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_91_3 : (11 : ZMod 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129)^1557196759954731005751338597423968991110793904420057788886942784148871941317650207133925376 = 373239753634984033184974116041816414329307207470082740818437093125412505679558811144364214 :=
  powBits_cert 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129 11 1557196759954731005751338597423968991110793904420057788886942784148871941317650207133925376 373239753634984033184974116041816414329307207470082740818437093125412505679558811144364214 ((List.range 300).map (Nat.testBit 1557196759954731005751338597423968991110793904420057788886942784148871941317650207133925376)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_91_1237 : (11 : ZMod 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129)^3776548326486817313867433946864920754512838895117359229313523324532429930438925320454144 = 3190852861094205176366262547418282135352523964355824083013372483642556142065939605114877545 :=
  powBits_cert 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129 11 3776548326486817313867433946864920754512838895117359229313523324532429930438925320454144 3190852861094205176366262547418282135352523964355824083013372483642556142065939605114877545 ((List.range 291).map (Nat.testBit 3776548326486817313867433946864920754512838895117359229313523324532429930438925320454144)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_91 : Nat.Prime 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129 := by
  apply lucas_primality _ 11 mod_91_1
  intro q hq hd
  change q ∣ (2^283) * (3^5) * (1237^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 1237 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (11 : ZMod 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129)^3776548326486817313867433946864920754512838895117359229313523324532429930438925320454144 ≠ 1
    rw [mod_91_1237]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129)^1557196759954731005751338597423968991110793904420057788886942784148871941317650207133925376 ≠ 1
      rw [mod_91_3]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (11 : ZMod 4671590279864193017254015792271906973332381713260173366660828352446615823952950621401776129)^2335795139932096508627007896135953486666190856630086683330414176223307911976475310700888064 ≠ 1
      rw [mod_91_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_92_1 : (3 : ZMod 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057)^47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805056 = 1 :=
  powBits_cert 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057 3 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805056 1 ((List.range 305).map (Nat.testBit 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805056)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_92_2 : (3 : ZMod 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057)^23965012116114798712183559773699002642760780994622591808021078118527569842039958300186902528 = 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805056 :=
  powBits_cert 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057 3 23965012116114798712183559773699002642760780994622591808021078118527569842039958300186902528 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805056 ((List.range 304).map (Nat.testBit 23965012116114798712183559773699002642760780994622591808021078118527569842039958300186902528)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_92_7 : (3 : ZMod 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057)^6847146318889942489195302792485429326503080284177883373720308033865019954868559514339115008 = 42065966272499719028979333906124314396220945464577562797637243988605727085565700105481002520 :=
  powBits_cert 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057 3 6847146318889942489195302792485429326503080284177883373720308033865019954868559514339115008 42065966272499719028979333906124314396220945464577562797637243988605727085565700105481002520 ((List.range 302).map (Nat.testBit 6847146318889942489195302792485429326503080284177883373720308033865019954868559514339115008)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_92_1721 : (3 : ZMod 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057)^27850101238948051960701405896221967045625544444651472176665982706016931832701869029851136 = 40591146435997638247125924722143260940414708693569020626915699141802498268430384780404564030 :=
  powBits_cert 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057 3 27850101238948051960701405896221967045625544444651472176665982706016931832701869029851136 40591146435997638247125924722143260940414708693569020626915699141802498268430384780404564030 ((List.range 294).map (Nat.testBit 27850101238948051960701405896221967045625544444651472176665982706016931832701869029851136)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_92 : Nat.Prime 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057 := by
  apply lucas_primality _ 3 mod_92_1
  intro q hq hd
  change q ∣ (2^291) * (7^1) * (1721^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 1721 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057)^27850101238948051960701405896221967045625544444651472176665982706016931832701869029851136 ≠ 1
    rw [mod_92_1721]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057)^6847146318889942489195302792485429326503080284177883373720308033865019954868559514339115008 ≠ 1
      rw [mod_92_7]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 47930024232229597424367119547398005285521561989245183616042156237055139684079916600373805057)^23965012116114798712183559773699002642760780994622591808021078118527569842039958300186902528 ≠ 1
      rw [mod_92_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_93_1 : (3 : ZMod 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993)^487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604992 = 1 :=
  powBits_cert 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993 3 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604992 1 ((List.range 308).map (Nat.testBit 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604992)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_93_2 : (3 : ZMod 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993)^243994736954423883227705017056800653286725394879591547739770674487414339786301074570525802496 = 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604992 :=
  powBits_cert 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993 3 243994736954423883227705017056800653286725394879591547739770674487414339786301074570525802496 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604992 ((List.range 307).map (Nat.testBit 243994736954423883227705017056800653286725394879591547739770674487414339786301074570525802496)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_93_7 : (3 : ZMod 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993)^69712781986978252350772862016228758081921541394169013639934478424975525653228878448721657856 = 79711364162804322517908056719280311402194133106242679871493689381713328847133313629237468137 :=
  powBits_cert 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993 3 69712781986978252350772862016228758081921541394169013639934478424975525653228878448721657856 79711364162804322517908056719280311402194133106242679871493689381713328847133313629237468137 ((List.range 306).map (Nat.testBit 69712781986978252350772862016228758081921541394169013639934478424975525653228878448721657856)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_93_8761 : (3 : ZMod 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993)^55700202477896103921402811792443934091251088889302944353331965412033863665403738059702272 = 388675389255242975226383284379408707415193915298778490465467898307810880162657674593940753116 :=
  powBits_cert 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993 3 55700202477896103921402811792443934091251088889302944353331965412033863665403738059702272 388675389255242975226383284379408707415193915298778490465467898307810880162657674593940753116 ((List.range 295).map (Nat.testBit 55700202477896103921402811792443934091251088889302944353331965412033863665403738059702272)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_93 : Nat.Prime 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993 := by
  apply lucas_primality _ 3 mod_93_1
  intro q hq hd
  change q ∣ (2^292) * (7^1) * (8761^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 8761 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993)^55700202477896103921402811792443934091251088889302944353331965412033863665403738059702272 ≠ 1
    rw [mod_93_8761]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993)^69712781986978252350772862016228758081921541394169013639934478424975525653228878448721657856 ≠ 1
      rw [mod_93_7]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 487989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993)^243994736954423883227705017056800653286725394879591547739770674487414339786301074570525802496 ≠ 1
      rw [mod_93_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_94_1 : (3 : ZMod 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577)^4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784576 = 1 :=
  powBits_cert 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577 3 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784576 1 ((List.range 312).map (Nat.testBit 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784576)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_94_2 : (3 : ZMod 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577)^2455607083612310194065238846797653627480337112072222362324472074578555204104941396634042892288 = 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784576 :=
  powBits_cert 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577 3 2455607083612310194065238846797653627480337112072222362324472074578555204104941396634042892288 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784576 ((List.range 311).map (Nat.testBit 2455607083612310194065238846797653627480337112072222362324472074578555204104941396634042892288)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_94_113 : (3 : ZMod 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577)^43462072276324074231243165430046966858059063930481811722557027868646994762919316754584829952 = 4498563966556111112143536244583945301551119414424112436504827832272595723816208574522806931044 :=
  powBits_cert 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577 3 43462072276324074231243165430046966858059063930481811722557027868646994762919316754584829952 4498563966556111112143536244583945301551119414424112436504827832272595723816208574522806931044 ((List.range 305).map (Nat.testBit 43462072276324074231243165430046966858059063930481811722557027868646994762919316754584829952)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_94_2731 : (3 : ZMod 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577)^1798320822857788498033862209298904157803249441283209346264717740445664741197320685927530496 = 4304545056702333996903984833080586406618335443999493921138300065404499886319436636002502177279 :=
  powBits_cert 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577 3 1798320822857788498033862209298904157803249441283209346264717740445664741197320685927530496 4304545056702333996903984833080586406618335443999493921138300065404499886319436636002502177279 ((List.range 300).map (Nat.testBit 1798320822857788498033862209298904157803249441283209346264717740445664741197320685927530496)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_94 : Nat.Prime 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577 := by
  apply lucas_primality _ 3 mod_94_1
  intro q hq hd
  change q ∣ (2^293) * (113^1) * (2731^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 2731 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577)^1798320822857788498033862209298904157803249441283209346264717740445664741197320685927530496 ≠ 1
    rw [mod_94_2731]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 113 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577)^43462072276324074231243165430046966858059063930481811722557027868646994762919316754584829952 ≠ 1
      rw [mod_94_113]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 4911214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577)^2455607083612310194065238846797653627480337112072222362324472074578555204104941396634042892288 ≠ 1
      rw [mod_94_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_95_1 : (3 : ZMod 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641)^49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088640 = 1 :=
  powBits_cert 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641 3 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088640 1 ((List.range 315).map (Nat.testBit 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088640)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_95_2 : (3 : ZMod 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641)^24953054136354850029886500793737254542205159238534698465214396710700747677944698608025935544320 = 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088640 :=
  powBits_cert 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641 3 24953054136354850029886500793737254542205159238534698465214396710700747677944698608025935544320 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088640 ((List.range 314).map (Nat.testBit 24953054136354850029886500793737254542205159238534698465214396710700747677944698608025935544320)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_95_5 : (3 : ZMod 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641)^9981221654541940011954600317494901816882063695413879386085758684280299071177879443210374217728 = 10827223291304768878302431397030076240645392283348553048816997567763878258638106917684952311614 :=
  powBits_cert 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641 3 9981221654541940011954600317494901816882063695413879386085758684280299071177879443210374217728 10827223291304768878302431397030076240645392283348553048816997567763878258638106917684952311614 ((List.range 313).map (Nat.testBit 9981221654541940011954600317494901816882063695413879386085758684280299071177879443210374217728)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_95_39199 : (3 : ZMod 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641)^1273147485209053803917778555255861350657167746041210156647587780846488312352085441364623360 = 48086039993285156706533467355218827651951998607162702406866441024162535877542005858392643236900 :=
  powBits_cert 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641 3 1273147485209053803917778555255861350657167746041210156647587780846488312352085441364623360 48086039993285156706533467355218827651951998607162702406866441024162535877542005858392643236900 ((List.range 300).map (Nat.testBit 1273147485209053803917778555255861350657167746041210156647587780846488312352085441364623360)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_95 : Nat.Prime 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641 := by
  apply lucas_primality _ 3 mod_95_1
  intro q hq hd
  change q ∣ (2^297) * (5^1) * (39199^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 39199 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641)^1273147485209053803917778555255861350657167746041210156647587780846488312352085441364623360 ≠ 1
    rw [mod_95_39199]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641)^9981221654541940011954600317494901816882063695413879386085758684280299071177879443210374217728 ≠ 1
      rw [mod_95_5]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 49906108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641)^24953054136354850029886500793737254542205159238534698465214396710700747677944698608025935544320 ≠ 1
      rw [mod_95_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_96_1 : (3 : ZMod 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193)^503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168192 = 1 :=
  powBits_cert 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193 3 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168192 1 ((List.range 318).map (Nat.testBit 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168192)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_96_2 : (3 : ZMod 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193)^251769498531037142318434813304645503193317287583535056833624414978404111125549363537443182084096 = 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168192 :=
  powBits_cert 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193 3 251769498531037142318434813304645503193317287583535056833624414978404111125549363537443182084096 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168192 ((List.range 317).map (Nat.testBit 251769498531037142318434813304645503193317287583535056833624414978404111125549363537443182084096)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_96_11 : (3 : ZMod 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193)^45776272460188571330624511509935546035148597742460919424295348177891656568281702461353305833472 = 355312289933482504551097834043332422121869655243027940181697482868271705217671433728488945870704 :=
  powBits_cert 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193 3 45776272460188571330624511509935546035148597742460919424295348177891656568281702461353305833472 355312289933482504551097834043332422121869655243027940181697482868271705217671433728488945870704 ((List.range 315).map (Nat.testBit 45776272460188571330624511509935546035148597742460919424295348177891656568281702461353305833472)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_96_53 : (3 : ZMod 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193)^9500735793624043106356030690741339743144048588057926672966959055788834382096202397639365361664 = 455280414837084340139823810152021062222886015885197447019279113701698818380257962988794752582342 :=
  powBits_cert 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193 3 9500735793624043106356030690741339743144048588057926672966959055788834382096202397639365361664 455280414837084340139823810152021062222886015885197447019279113701698818380257962988794752582342 ((List.range 313).map (Nat.testBit 9500735793624043106356030690741339743144048588057926672966959055788834382096202397639365361664)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_96 : Nat.Prime 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193 := by
  apply lucas_primality _ 3 mod_96_1
  intro q hq hd
  change q ∣ (2^303) * (11^1) * (53^2) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 53 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193)^9500735793624043106356030690741339743144048588057926672966959055788834382096202397639365361664 ≠ 1
    rw [mod_96_53]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193)^45776272460188571330624511509935546035148597742460919424295348177891656568281702461353305833472 ≠ 1
      rw [mod_96_11]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 503538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193)^251769498531037142318434813304645503193317287583535056833624414978404111125549363537443182084096 ≠ 1
      rw [mod_96_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_97_1 : (13 : ZMod 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609)^5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604608 = 1 :=
  powBits_cert 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609 13 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604608 1 ((List.range 322).map (Nat.testBit 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604608)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_97_2 : (13 : ZMod 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609)^2546914229354913291605782718000999152275295138474094757915368948389580356619298937087926472802304 = 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604608 :=
  powBits_cert 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609 13 2546914229354913291605782718000999152275295138474094757915368948389580356619298937087926472802304 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604608 ((List.range 321).map (Nat.testBit 2546914229354913291605782718000999152275295138474094757915368948389580356619298937087926472802304)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_97_3 : (13 : ZMod 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609)^1697942819569942194403855145333999434850196758982729838610245965593053571079532624725284315201536 = 1244145431289702033843063747001647329206641029214492996043212833307980394088433637418528032274651 :=
  powBits_cert 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609 13 1697942819569942194403855145333999434850196758982729838610245965593053571079532624725284315201536 1244145431289702033843063747001647329206641029214492996043212833307980394088433637418528032274651 ((List.range 320).map (Nat.testBit 1697942819569942194403855145333999434850196758982729838610245965593053571079532624725284315201536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_97_11 : (13 : ZMod 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609)^463075314428166053019233221454727118595508206995289955984612536070832792112599806743259358691328 = 1829153585104735340748182776104049899498733300318086077059079069796120030624159274322751059162805 :=
  powBits_cert 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609 13 463075314428166053019233221454727118595508206995289955984612536070832792112599806743259358691328 1829153585104735340748182776104049899498733300318086077059079069796120030624159274322751059162805 ((List.range 318).map (Nat.testBit 463075314428166053019233221454727118595508206995289955984612536070832792112599806743259358691328)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_97_37 : (13 : ZMod 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609)^137671039424589907654366633405459413636502439917518635562992916129166505763205347950698728259584 = 3804891109607055154368413750623388024411902665292727033553290174031219538894853258182457236997648 :=
  powBits_cert 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609 13 137671039424589907654366633405459413636502439917518635562992916129166505763205347950698728259584 3804891109607055154368413750623388024411902665292727033553290174031219538894853258182457236997648 ((List.range 317).map (Nat.testBit 137671039424589907654366633405459413636502439917518635562992916129166505763205347950698728259584)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_97 : Nat.Prime 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609 := by
  apply lucas_primality _ 13 mod_97_1
  intro q hq hd
  change q ∣ (2^311) * (3^1) * (11^1) * (37^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (13 : ZMod 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609)^137671039424589907654366633405459413636502439917518635562992916129166505763205347950698728259584 ≠ 1
    rw [mod_97_37]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (13 : ZMod 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609)^463075314428166053019233221454727118595508206995289955984612536070832792112599806743259358691328 ≠ 1
      rw [mod_97_11]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (13 : ZMod 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609)^1697942819569942194403855145333999434850196758982729838610245965593053571079532624725284315201536 ≠ 1
        rw [mod_97_3]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (13 : ZMod 5093828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609)^2546914229354913291605782718000999152275295138474094757915368948389580356619298937087926472802304 ≠ 1
        rw [mod_97_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_98_1 : (3 : ZMod 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801)^52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980800 = 1 :=
  powBits_cert 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801 3 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980800 1 ((List.range 325).map (Nat.testBit 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980800)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_98_2 : (3 : ZMod 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801)^26054504951708610837807927733031310431112701342344791020136490803422278576492981806768125797990400 = 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980800 :=
  powBits_cert 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801 3 26054504951708610837807927733031310431112701342344791020136490803422278576492981806768125797990400 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980800 ((List.range 324).map (Nat.testBit 26054504951708610837807927733031310431112701342344791020136490803422278576492981806768125797990400)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_98_5 : (3 : ZMod 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801)^10421801980683444335123171093212524172445080536937916408054596321368911430597192722707250319196160 = 38863790801147062357076078655013587218423385182160159049830444467871226187497622329770355065226839 :=
  powBits_cert 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801 3 10421801980683444335123171093212524172445080536937916408054596321368911430597192722707250319196160 38863790801147062357076078655013587218423385182160159049830444467871226187497622329770355065226839 ((List.range 323).map (Nat.testBit 10421801980683444335123171093212524172445080536937916408054596321368911430597192722707250319196160)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_98_7 : (3 : ZMod 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801)^7444144271916745953659407923723231551746486097812797434324711658120651021855137659076607370854400 = 36893007741433047608353976244063704271733421105451330244081670309835349477746198668744641918209858 :=
  powBits_cert 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801 3 7444144271916745953659407923723231551746486097812797434324711658120651021855137659076607370854400 36893007741433047608353976244063704271733421105451330244081670309835349477746198668744641918209858 ((List.range 322).map (Nat.testBit 7444144271916745953659407923723231551746486097812797434324711658120651021855137659076607370854400)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_98_571 : (3 : ZMod 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801)^91259211739784976664826366840740141615105784036233944028499092131076282229397484437016202444800 = 40475841761880473469533132364211482371713928043553652298758159026636461465899891488762690154474023 :=
  powBits_cert 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801 3 91259211739784976664826366840740141615105784036233944028499092131076282229397484437016202444800 40475841761880473469533132364211482371713928043553652298758159026636461465899891488762690154474023 ((List.range 316).map (Nat.testBit 91259211739784976664826366840740141615105784036233944028499092131076282229397484437016202444800)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_98 : Nat.Prime 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801 := by
  apply lucas_primality _ 3 mod_98_1
  intro q hq hd
  change q ∣ (2^308) * (5^2) * (7^1) * (571^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 571 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801)^91259211739784976664826366840740141615105784036233944028499092131076282229397484437016202444800 ≠ 1
    rw [mod_98_571]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801)^7444144271916745953659407923723231551746486097812797434324711658120651021855137659076607370854400 ≠ 1
      rw [mod_98_7]
      decide
    case inl =>
      rcases hq.dvd_mul.mp hd with hd | hd
      case inr =>
        have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801)^10421801980683444335123171093212524172445080536937916408054596321368911430597192722707250319196160 ≠ 1
        rw [mod_98_5]
        decide
      case inl =>
        have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        change (3 : ZMod 52109009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801)^26054504951708610837807927733031310431112701342344791020136490803422278576492981806768125797990400 ≠ 1
        rw [mod_98_2]
        decide


set_option maxRecDepth 4096 in
private theorem mod_99_1 : (3 : ZMod 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433)^523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202432 = 1 :=
  powBits_cert 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433 3 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202432 1 ((List.range 328).map (Nat.testBit 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202432)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_99_2 : (3 : ZMod 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433)^261541600109284560323259181256213986657563968585123584870156118120294138766874838597733474910601216 = 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202432 :=
  powBits_cert 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433 3 261541600109284560323259181256213986657563968585123584870156118120294138766874838597733474910601216 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202432 ((List.range 327).map (Nat.testBit 261541600109284560323259181256213986657563968585123584870156118120294138766874838597733474910601216)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_99_7 : (3 : ZMod 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433)^74726171459795588663788337501775424759303991024321024248616033748655468219107096742209564260171776 = 484309672747959272016020934262182718703058505115980659242622142303252738303541957929074489995570929 :=
  powBits_cert 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433 3 74726171459795588663788337501775424759303991024321024248616033748655468219107096742209564260171776 484309672747959272016020934262182718703058505115980659242622142303252738303541957929074489995570929 ((List.range 326).map (Nat.testBit 74726171459795588663788337501775424759303991024321024248616033748655468219107096742209564260171776)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_99_2239 : (3 : ZMod 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433)^233623582053849540261955499112294762534670807132758896712957675855555282507257560158761478258688 = 158436381926676749587742477954154405407868474899150957949982109646856693155027152806935019072168746 :=
  powBits_cert 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433 3 233623582053849540261955499112294762534670807132758896712957675855555282507257560158761478258688 158436381926676749587742477954154405407868474899150957949982109646856693155027152806935019072168746 ((List.range 317).map (Nat.testBit 233623582053849540261955499112294762534670807132758896712957675855555282507257560158761478258688)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_99 : Nat.Prime 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433 := by
  apply lucas_primality _ 3 mod_99_1
  intro q hq hd
  change q ∣ (2^314) * (7^1) * (2239^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 2239 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433)^233623582053849540261955499112294762534670807132758896712957675855555282507257560158761478258688 ≠ 1
    rw [mod_99_2239]
    decide
  case inl =>
    rcases hq.dvd_mul.mp hd with hd | hd
    case inr =>
      have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433)^74726171459795588663788337501775424759303991024321024248616033748655468219107096742209564260171776 ≠ 1
      rw [mod_99_7]
      decide
    case inl =>
      have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (3 : ZMod 523083200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433)^261541600109284560323259181256213986657563968585123584870156118120294138766874838597733474910601216 ≠ 1
      rw [mod_99_2]
      decide


set_option maxRecDepth 4096 in
private theorem mod_100_1 : (3 : ZMod 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003393)^5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003392 = 1 :=
  powBits_cert 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003393 3 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003392 1 ((List.range 332).map (Nat.testBit 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003392)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_100_2 : (3 : ZMod 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003393)^2707330193232317265215652590355748406007137314828895563208344815389541280243746574645510336409501696 = 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003392 :=
  powBits_cert 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003393 3 2707330193232317265215652590355748406007137314828895563208344815389541280243746574645510336409501696 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003392 ((List.range 331).map (Nat.testBit 2707330193232317265215652590355748406007137314828895563208344815389541280243746574645510336409501696)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem mod_100_81119 : (3 : ZMod 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003393)^66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768 = 4865541638650490982342022505418668268652786848922423327508888550334974622439419589936247383929671053 :=
  powBits_cert 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003393 3 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768 4865541638650490982342022505418668268652786848922423327508888550334974622439419589936247383929671053 ((List.range 316).map (Nat.testBit 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768)) (by decide +kernel) (by decide +kernel)

private theorem witnessPrime_100 : Nat.Prime 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003393 := by
  apply lucas_primality _ 3 mod_100_1
  intro q hq hd
  change q ∣ (2^315) * (81119^1) at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  case inr =>
    have he : q = 81119 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003393)^66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768 ≠ 1
    rw [mod_100_81119]
    decide
  case inl =>
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    change (3 : ZMod 5414660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003393)^2707330193232317265215652590355748406007137314828895563208344815389541280243746574645510336409501696 ≠ 1
    rw [mod_100_2]
    decide


private theorem count_prime_step {n c : ℕ} (hc : Nat.count Nat.Prime n = c) (hp : n.Prime) :
    Nat.count Nat.Prime (n+1) = c+1 := by simp [Nat.count_succ, hc, hp]
private theorem count_composite_step {n c : ℕ} (hc : Nat.count Nat.Prime n = c) (hp : ¬ n.Prime) :
    Nat.count Nat.Prime (n+1) = c := by simp [Nat.count_succ, hc, hp]
private theorem counted_0 : Nat.count Nat.Prime 0 = 0 := by simp



private theorem counted_2 : Nat.count Nat.Prime 2 = 0 := by
  have h1 : Nat.count Nat.Prime 1 = 0 := count_composite_step (n := 0) counted_0 (by norm_num)
  have h2 : Nat.count Nat.Prime 2 = 0 := count_composite_step (n := 1) h1 (by norm_num)
  exact h2

private theorem counted_3 : Nat.count Nat.Prime 3 = 1 := by
  have h3 : Nat.count Nat.Prime 3 = 1 := count_prime_step (n := 2) counted_2 (by norm_num)
  exact h3

private theorem counted_5 : Nat.count Nat.Prime 5 = 2 := by
  have h4 : Nat.count Nat.Prime 4 = 2 := count_prime_step (n := 3) counted_3 (by norm_num)
  have h5 : Nat.count Nat.Prime 5 = 2 := count_composite_step (n := 4) h4 (by norm_num)
  exact h5

private theorem counted_7 : Nat.count Nat.Prime 7 = 3 := by
  have h6 : Nat.count Nat.Prime 6 = 3 := count_prime_step (n := 5) counted_5 (by norm_num)
  have h7 : Nat.count Nat.Prime 7 = 3 := count_composite_step (n := 6) h6 (by norm_num)
  exact h7

private theorem counted_11 : Nat.count Nat.Prime 11 = 4 := by
  have h8 : Nat.count Nat.Prime 8 = 4 := count_prime_step (n := 7) counted_7 (by norm_num)
  have h9 : Nat.count Nat.Prime 9 = 4 := count_composite_step (n := 8) h8 (by norm_num)
  have h10 : Nat.count Nat.Prime 10 = 4 := count_composite_step (n := 9) h9 (by norm_num)
  have h11 : Nat.count Nat.Prime 11 = 4 := count_composite_step (n := 10) h10 (by norm_num)
  exact h11

private theorem counted_13 : Nat.count Nat.Prime 13 = 5 := by
  have h12 : Nat.count Nat.Prime 12 = 5 := count_prime_step (n := 11) counted_11 (by norm_num)
  have h13 : Nat.count Nat.Prime 13 = 5 := count_composite_step (n := 12) h12 (by norm_num)
  exact h13

private theorem counted_17 : Nat.count Nat.Prime 17 = 6 := by
  have h14 : Nat.count Nat.Prime 14 = 6 := count_prime_step (n := 13) counted_13 (by norm_num)
  have h15 : Nat.count Nat.Prime 15 = 6 := count_composite_step (n := 14) h14 (by norm_num)
  have h16 : Nat.count Nat.Prime 16 = 6 := count_composite_step (n := 15) h15 (by norm_num)
  have h17 : Nat.count Nat.Prime 17 = 6 := count_composite_step (n := 16) h16 (by norm_num)
  exact h17

private theorem counted_19 : Nat.count Nat.Prime 19 = 7 := by
  have h18 : Nat.count Nat.Prime 18 = 7 := count_prime_step (n := 17) counted_17 (by norm_num)
  have h19 : Nat.count Nat.Prime 19 = 7 := count_composite_step (n := 18) h18 (by norm_num)
  exact h19

private theorem counted_23 : Nat.count Nat.Prime 23 = 8 := by
  have h20 : Nat.count Nat.Prime 20 = 8 := count_prime_step (n := 19) counted_19 (by norm_num)
  have h21 : Nat.count Nat.Prime 21 = 8 := count_composite_step (n := 20) h20 (by norm_num)
  have h22 : Nat.count Nat.Prime 22 = 8 := count_composite_step (n := 21) h21 (by norm_num)
  have h23 : Nat.count Nat.Prime 23 = 8 := count_composite_step (n := 22) h22 (by norm_num)
  exact h23

private theorem counted_29 : Nat.count Nat.Prime 29 = 9 := by
  have h24 : Nat.count Nat.Prime 24 = 9 := count_prime_step (n := 23) counted_23 (by norm_num)
  have h25 : Nat.count Nat.Prime 25 = 9 := count_composite_step (n := 24) h24 (by norm_num)
  have h26 : Nat.count Nat.Prime 26 = 9 := count_composite_step (n := 25) h25 (by norm_num)
  have h27 : Nat.count Nat.Prime 27 = 9 := count_composite_step (n := 26) h26 (by norm_num)
  have h28 : Nat.count Nat.Prime 28 = 9 := count_composite_step (n := 27) h27 (by norm_num)
  have h29 : Nat.count Nat.Prime 29 = 9 := count_composite_step (n := 28) h28 (by norm_num)
  exact h29

private theorem counted_31 : Nat.count Nat.Prime 31 = 10 := by
  have h30 : Nat.count Nat.Prime 30 = 10 := count_prime_step (n := 29) counted_29 (by norm_num)
  have h31 : Nat.count Nat.Prime 31 = 10 := count_composite_step (n := 30) h30 (by norm_num)
  exact h31

private theorem counted_37 : Nat.count Nat.Prime 37 = 11 := by
  have h32 : Nat.count Nat.Prime 32 = 11 := count_prime_step (n := 31) counted_31 (by norm_num)
  have h33 : Nat.count Nat.Prime 33 = 11 := count_composite_step (n := 32) h32 (by norm_num)
  have h34 : Nat.count Nat.Prime 34 = 11 := count_composite_step (n := 33) h33 (by norm_num)
  have h35 : Nat.count Nat.Prime 35 = 11 := count_composite_step (n := 34) h34 (by norm_num)
  have h36 : Nat.count Nat.Prime 36 = 11 := count_composite_step (n := 35) h35 (by norm_num)
  have h37 : Nat.count Nat.Prime 37 = 11 := count_composite_step (n := 36) h36 (by norm_num)
  exact h37

private theorem counted_41 : Nat.count Nat.Prime 41 = 12 := by
  have h38 : Nat.count Nat.Prime 38 = 12 := count_prime_step (n := 37) counted_37 (by norm_num)
  have h39 : Nat.count Nat.Prime 39 = 12 := count_composite_step (n := 38) h38 (by norm_num)
  have h40 : Nat.count Nat.Prime 40 = 12 := count_composite_step (n := 39) h39 (by norm_num)
  have h41 : Nat.count Nat.Prime 41 = 12 := count_composite_step (n := 40) h40 (by norm_num)
  exact h41

private theorem counted_43 : Nat.count Nat.Prime 43 = 13 := by
  have h42 : Nat.count Nat.Prime 42 = 13 := count_prime_step (n := 41) counted_41 (by norm_num)
  have h43 : Nat.count Nat.Prime 43 = 13 := count_composite_step (n := 42) h42 (by norm_num)
  exact h43

private theorem counted_47 : Nat.count Nat.Prime 47 = 14 := by
  have h44 : Nat.count Nat.Prime 44 = 14 := count_prime_step (n := 43) counted_43 (by norm_num)
  have h45 : Nat.count Nat.Prime 45 = 14 := count_composite_step (n := 44) h44 (by norm_num)
  have h46 : Nat.count Nat.Prime 46 = 14 := count_composite_step (n := 45) h45 (by norm_num)
  have h47 : Nat.count Nat.Prime 47 = 14 := count_composite_step (n := 46) h46 (by norm_num)
  exact h47

private theorem counted_53 : Nat.count Nat.Prime 53 = 15 := by
  have h48 : Nat.count Nat.Prime 48 = 15 := count_prime_step (n := 47) counted_47 (by norm_num)
  have h49 : Nat.count Nat.Prime 49 = 15 := count_composite_step (n := 48) h48 (by norm_num)
  have h50 : Nat.count Nat.Prime 50 = 15 := count_composite_step (n := 49) h49 (by norm_num)
  have h51 : Nat.count Nat.Prime 51 = 15 := count_composite_step (n := 50) h50 (by norm_num)
  have h52 : Nat.count Nat.Prime 52 = 15 := count_composite_step (n := 51) h51 (by norm_num)
  have h53 : Nat.count Nat.Prime 53 = 15 := count_composite_step (n := 52) h52 (by norm_num)
  exact h53

private theorem counted_59 : Nat.count Nat.Prime 59 = 16 := by
  have h54 : Nat.count Nat.Prime 54 = 16 := count_prime_step (n := 53) counted_53 (by norm_num)
  have h55 : Nat.count Nat.Prime 55 = 16 := count_composite_step (n := 54) h54 (by norm_num)
  have h56 : Nat.count Nat.Prime 56 = 16 := count_composite_step (n := 55) h55 (by norm_num)
  have h57 : Nat.count Nat.Prime 57 = 16 := count_composite_step (n := 56) h56 (by norm_num)
  have h58 : Nat.count Nat.Prime 58 = 16 := count_composite_step (n := 57) h57 (by norm_num)
  have h59 : Nat.count Nat.Prime 59 = 16 := count_composite_step (n := 58) h58 (by norm_num)
  exact h59

private theorem counted_61 : Nat.count Nat.Prime 61 = 17 := by
  have h60 : Nat.count Nat.Prime 60 = 17 := count_prime_step (n := 59) counted_59 (by norm_num)
  have h61 : Nat.count Nat.Prime 61 = 17 := count_composite_step (n := 60) h60 (by norm_num)
  exact h61

private theorem counted_67 : Nat.count Nat.Prime 67 = 18 := by
  have h62 : Nat.count Nat.Prime 62 = 18 := count_prime_step (n := 61) counted_61 (by norm_num)
  have h63 : Nat.count Nat.Prime 63 = 18 := count_composite_step (n := 62) h62 (by norm_num)
  have h64 : Nat.count Nat.Prime 64 = 18 := count_composite_step (n := 63) h63 (by norm_num)
  have h65 : Nat.count Nat.Prime 65 = 18 := count_composite_step (n := 64) h64 (by norm_num)
  have h66 : Nat.count Nat.Prime 66 = 18 := count_composite_step (n := 65) h65 (by norm_num)
  have h67 : Nat.count Nat.Prime 67 = 18 := count_composite_step (n := 66) h66 (by norm_num)
  exact h67

private theorem counted_71 : Nat.count Nat.Prime 71 = 19 := by
  have h68 : Nat.count Nat.Prime 68 = 19 := count_prime_step (n := 67) counted_67 (by norm_num)
  have h69 : Nat.count Nat.Prime 69 = 19 := count_composite_step (n := 68) h68 (by norm_num)
  have h70 : Nat.count Nat.Prime 70 = 19 := count_composite_step (n := 69) h69 (by norm_num)
  have h71 : Nat.count Nat.Prime 71 = 19 := count_composite_step (n := 70) h70 (by norm_num)
  exact h71

private theorem counted_73 : Nat.count Nat.Prime 73 = 20 := by
  have h72 : Nat.count Nat.Prime 72 = 20 := count_prime_step (n := 71) counted_71 (by norm_num)
  have h73 : Nat.count Nat.Prime 73 = 20 := count_composite_step (n := 72) h72 (by norm_num)
  exact h73

private theorem counted_79 : Nat.count Nat.Prime 79 = 21 := by
  have h74 : Nat.count Nat.Prime 74 = 21 := count_prime_step (n := 73) counted_73 (by norm_num)
  have h75 : Nat.count Nat.Prime 75 = 21 := count_composite_step (n := 74) h74 (by norm_num)
  have h76 : Nat.count Nat.Prime 76 = 21 := count_composite_step (n := 75) h75 (by norm_num)
  have h77 : Nat.count Nat.Prime 77 = 21 := count_composite_step (n := 76) h76 (by norm_num)
  have h78 : Nat.count Nat.Prime 78 = 21 := count_composite_step (n := 77) h77 (by norm_num)
  have h79 : Nat.count Nat.Prime 79 = 21 := count_composite_step (n := 78) h78 (by norm_num)
  exact h79

private theorem counted_83 : Nat.count Nat.Prime 83 = 22 := by
  have h80 : Nat.count Nat.Prime 80 = 22 := count_prime_step (n := 79) counted_79 (by norm_num)
  have h81 : Nat.count Nat.Prime 81 = 22 := count_composite_step (n := 80) h80 (by norm_num)
  have h82 : Nat.count Nat.Prime 82 = 22 := count_composite_step (n := 81) h81 (by norm_num)
  have h83 : Nat.count Nat.Prime 83 = 22 := count_composite_step (n := 82) h82 (by norm_num)
  exact h83

private theorem counted_89 : Nat.count Nat.Prime 89 = 23 := by
  have h84 : Nat.count Nat.Prime 84 = 23 := count_prime_step (n := 83) counted_83 (by norm_num)
  have h85 : Nat.count Nat.Prime 85 = 23 := count_composite_step (n := 84) h84 (by norm_num)
  have h86 : Nat.count Nat.Prime 86 = 23 := count_composite_step (n := 85) h85 (by norm_num)
  have h87 : Nat.count Nat.Prime 87 = 23 := count_composite_step (n := 86) h86 (by norm_num)
  have h88 : Nat.count Nat.Prime 88 = 23 := count_composite_step (n := 87) h87 (by norm_num)
  have h89 : Nat.count Nat.Prime 89 = 23 := count_composite_step (n := 88) h88 (by norm_num)
  exact h89

private theorem counted_97 : Nat.count Nat.Prime 97 = 24 := by
  have h90 : Nat.count Nat.Prime 90 = 24 := count_prime_step (n := 89) counted_89 (by norm_num)
  have h91 : Nat.count Nat.Prime 91 = 24 := count_composite_step (n := 90) h90 (by norm_num)
  have h92 : Nat.count Nat.Prime 92 = 24 := count_composite_step (n := 91) h91 (by norm_num)
  have h93 : Nat.count Nat.Prime 93 = 24 := count_composite_step (n := 92) h92 (by norm_num)
  have h94 : Nat.count Nat.Prime 94 = 24 := count_composite_step (n := 93) h93 (by norm_num)
  have h95 : Nat.count Nat.Prime 95 = 24 := count_composite_step (n := 94) h94 (by norm_num)
  have h96 : Nat.count Nat.Prime 96 = 24 := count_composite_step (n := 95) h95 (by norm_num)
  have h97 : Nat.count Nat.Prime 97 = 24 := count_composite_step (n := 96) h96 (by norm_num)
  exact h97

private theorem counted_101 : Nat.count Nat.Prime 101 = 25 := by
  have h98 : Nat.count Nat.Prime 98 = 25 := count_prime_step (n := 97) counted_97 (by norm_num)
  have h99 : Nat.count Nat.Prime 99 = 25 := count_composite_step (n := 98) h98 (by norm_num)
  have h100 : Nat.count Nat.Prime 100 = 25 := count_composite_step (n := 99) h99 (by norm_num)
  have h101 : Nat.count Nat.Prime 101 = 25 := count_composite_step (n := 100) h100 (by norm_num)
  exact h101

private theorem counted_103 : Nat.count Nat.Prime 103 = 26 := by
  have h102 : Nat.count Nat.Prime 102 = 26 := count_prime_step (n := 101) counted_101 (by norm_num)
  have h103 : Nat.count Nat.Prime 103 = 26 := count_composite_step (n := 102) h102 (by norm_num)
  exact h103

private theorem counted_107 : Nat.count Nat.Prime 107 = 27 := by
  have h104 : Nat.count Nat.Prime 104 = 27 := count_prime_step (n := 103) counted_103 (by norm_num)
  have h105 : Nat.count Nat.Prime 105 = 27 := count_composite_step (n := 104) h104 (by norm_num)
  have h106 : Nat.count Nat.Prime 106 = 27 := count_composite_step (n := 105) h105 (by norm_num)
  have h107 : Nat.count Nat.Prime 107 = 27 := count_composite_step (n := 106) h106 (by norm_num)
  exact h107

private theorem counted_109 : Nat.count Nat.Prime 109 = 28 := by
  have h108 : Nat.count Nat.Prime 108 = 28 := count_prime_step (n := 107) counted_107 (by norm_num)
  have h109 : Nat.count Nat.Prime 109 = 28 := count_composite_step (n := 108) h108 (by norm_num)
  exact h109

private theorem counted_113 : Nat.count Nat.Prime 113 = 29 := by
  have h110 : Nat.count Nat.Prime 110 = 29 := count_prime_step (n := 109) counted_109 (by norm_num)
  have h111 : Nat.count Nat.Prime 111 = 29 := count_composite_step (n := 110) h110 (by norm_num)
  have h112 : Nat.count Nat.Prime 112 = 29 := count_composite_step (n := 111) h111 (by norm_num)
  have h113 : Nat.count Nat.Prime 113 = 29 := count_composite_step (n := 112) h112 (by norm_num)
  exact h113

private theorem counted_127 : Nat.count Nat.Prime 127 = 30 := by
  have h114 : Nat.count Nat.Prime 114 = 30 := count_prime_step (n := 113) counted_113 (by norm_num)
  have h115 : Nat.count Nat.Prime 115 = 30 := count_composite_step (n := 114) h114 (by norm_num)
  have h116 : Nat.count Nat.Prime 116 = 30 := count_composite_step (n := 115) h115 (by norm_num)
  have h117 : Nat.count Nat.Prime 117 = 30 := count_composite_step (n := 116) h116 (by norm_num)
  have h118 : Nat.count Nat.Prime 118 = 30 := count_composite_step (n := 117) h117 (by norm_num)
  have h119 : Nat.count Nat.Prime 119 = 30 := count_composite_step (n := 118) h118 (by norm_num)
  have h120 : Nat.count Nat.Prime 120 = 30 := count_composite_step (n := 119) h119 (by norm_num)
  have h121 : Nat.count Nat.Prime 121 = 30 := count_composite_step (n := 120) h120 (by norm_num)
  have h122 : Nat.count Nat.Prime 122 = 30 := count_composite_step (n := 121) h121 (by norm_num)
  have h123 : Nat.count Nat.Prime 123 = 30 := count_composite_step (n := 122) h122 (by norm_num)
  have h124 : Nat.count Nat.Prime 124 = 30 := count_composite_step (n := 123) h123 (by norm_num)
  have h125 : Nat.count Nat.Prime 125 = 30 := count_composite_step (n := 124) h124 (by norm_num)
  have h126 : Nat.count Nat.Prime 126 = 30 := count_composite_step (n := 125) h125 (by norm_num)
  have h127 : Nat.count Nat.Prime 127 = 30 := count_composite_step (n := 126) h126 (by norm_num)
  exact h127

private theorem counted_131 : Nat.count Nat.Prime 131 = 31 := by
  have h128 : Nat.count Nat.Prime 128 = 31 := count_prime_step (n := 127) counted_127 (by norm_num)
  have h129 : Nat.count Nat.Prime 129 = 31 := count_composite_step (n := 128) h128 (by norm_num)
  have h130 : Nat.count Nat.Prime 130 = 31 := count_composite_step (n := 129) h129 (by norm_num)
  have h131 : Nat.count Nat.Prime 131 = 31 := count_composite_step (n := 130) h130 (by norm_num)
  exact h131

private theorem counted_137 : Nat.count Nat.Prime 137 = 32 := by
  have h132 : Nat.count Nat.Prime 132 = 32 := count_prime_step (n := 131) counted_131 (by norm_num)
  have h133 : Nat.count Nat.Prime 133 = 32 := count_composite_step (n := 132) h132 (by norm_num)
  have h134 : Nat.count Nat.Prime 134 = 32 := count_composite_step (n := 133) h133 (by norm_num)
  have h135 : Nat.count Nat.Prime 135 = 32 := count_composite_step (n := 134) h134 (by norm_num)
  have h136 : Nat.count Nat.Prime 136 = 32 := count_composite_step (n := 135) h135 (by norm_num)
  have h137 : Nat.count Nat.Prime 137 = 32 := count_composite_step (n := 136) h136 (by norm_num)
  exact h137

private theorem counted_139 : Nat.count Nat.Prime 139 = 33 := by
  have h138 : Nat.count Nat.Prime 138 = 33 := count_prime_step (n := 137) counted_137 (by norm_num)
  have h139 : Nat.count Nat.Prime 139 = 33 := count_composite_step (n := 138) h138 (by norm_num)
  exact h139

private theorem counted_149 : Nat.count Nat.Prime 149 = 34 := by
  have h140 : Nat.count Nat.Prime 140 = 34 := count_prime_step (n := 139) counted_139 (by norm_num)
  have h141 : Nat.count Nat.Prime 141 = 34 := count_composite_step (n := 140) h140 (by norm_num)
  have h142 : Nat.count Nat.Prime 142 = 34 := count_composite_step (n := 141) h141 (by norm_num)
  have h143 : Nat.count Nat.Prime 143 = 34 := count_composite_step (n := 142) h142 (by norm_num)
  have h144 : Nat.count Nat.Prime 144 = 34 := count_composite_step (n := 143) h143 (by norm_num)
  have h145 : Nat.count Nat.Prime 145 = 34 := count_composite_step (n := 144) h144 (by norm_num)
  have h146 : Nat.count Nat.Prime 146 = 34 := count_composite_step (n := 145) h145 (by norm_num)
  have h147 : Nat.count Nat.Prime 147 = 34 := count_composite_step (n := 146) h146 (by norm_num)
  have h148 : Nat.count Nat.Prime 148 = 34 := count_composite_step (n := 147) h147 (by norm_num)
  have h149 : Nat.count Nat.Prime 149 = 34 := count_composite_step (n := 148) h148 (by norm_num)
  exact h149

private theorem counted_151 : Nat.count Nat.Prime 151 = 35 := by
  have h150 : Nat.count Nat.Prime 150 = 35 := count_prime_step (n := 149) counted_149 (by norm_num)
  have h151 : Nat.count Nat.Prime 151 = 35 := count_composite_step (n := 150) h150 (by norm_num)
  exact h151

private theorem counted_157 : Nat.count Nat.Prime 157 = 36 := by
  have h152 : Nat.count Nat.Prime 152 = 36 := count_prime_step (n := 151) counted_151 (by norm_num)
  have h153 : Nat.count Nat.Prime 153 = 36 := count_composite_step (n := 152) h152 (by norm_num)
  have h154 : Nat.count Nat.Prime 154 = 36 := count_composite_step (n := 153) h153 (by norm_num)
  have h155 : Nat.count Nat.Prime 155 = 36 := count_composite_step (n := 154) h154 (by norm_num)
  have h156 : Nat.count Nat.Prime 156 = 36 := count_composite_step (n := 155) h155 (by norm_num)
  have h157 : Nat.count Nat.Prime 157 = 36 := count_composite_step (n := 156) h156 (by norm_num)
  exact h157

private theorem counted_163 : Nat.count Nat.Prime 163 = 37 := by
  have h158 : Nat.count Nat.Prime 158 = 37 := count_prime_step (n := 157) counted_157 (by norm_num)
  have h159 : Nat.count Nat.Prime 159 = 37 := count_composite_step (n := 158) h158 (by norm_num)
  have h160 : Nat.count Nat.Prime 160 = 37 := count_composite_step (n := 159) h159 (by norm_num)
  have h161 : Nat.count Nat.Prime 161 = 37 := count_composite_step (n := 160) h160 (by norm_num)
  have h162 : Nat.count Nat.Prime 162 = 37 := count_composite_step (n := 161) h161 (by norm_num)
  have h163 : Nat.count Nat.Prime 163 = 37 := count_composite_step (n := 162) h162 (by norm_num)
  exact h163

private theorem counted_167 : Nat.count Nat.Prime 167 = 38 := by
  have h164 : Nat.count Nat.Prime 164 = 38 := count_prime_step (n := 163) counted_163 (by norm_num)
  have h165 : Nat.count Nat.Prime 165 = 38 := count_composite_step (n := 164) h164 (by norm_num)
  have h166 : Nat.count Nat.Prime 166 = 38 := count_composite_step (n := 165) h165 (by norm_num)
  have h167 : Nat.count Nat.Prime 167 = 38 := count_composite_step (n := 166) h166 (by norm_num)
  exact h167

private theorem counted_173 : Nat.count Nat.Prime 173 = 39 := by
  have h168 : Nat.count Nat.Prime 168 = 39 := count_prime_step (n := 167) counted_167 (by norm_num)
  have h169 : Nat.count Nat.Prime 169 = 39 := count_composite_step (n := 168) h168 (by norm_num)
  have h170 : Nat.count Nat.Prime 170 = 39 := count_composite_step (n := 169) h169 (by norm_num)
  have h171 : Nat.count Nat.Prime 171 = 39 := count_composite_step (n := 170) h170 (by norm_num)
  have h172 : Nat.count Nat.Prime 172 = 39 := count_composite_step (n := 171) h171 (by norm_num)
  have h173 : Nat.count Nat.Prime 173 = 39 := count_composite_step (n := 172) h172 (by norm_num)
  exact h173

private theorem counted_179 : Nat.count Nat.Prime 179 = 40 := by
  have h174 : Nat.count Nat.Prime 174 = 40 := count_prime_step (n := 173) counted_173 (by norm_num)
  have h175 : Nat.count Nat.Prime 175 = 40 := count_composite_step (n := 174) h174 (by norm_num)
  have h176 : Nat.count Nat.Prime 176 = 40 := count_composite_step (n := 175) h175 (by norm_num)
  have h177 : Nat.count Nat.Prime 177 = 40 := count_composite_step (n := 176) h176 (by norm_num)
  have h178 : Nat.count Nat.Prime 178 = 40 := count_composite_step (n := 177) h177 (by norm_num)
  have h179 : Nat.count Nat.Prime 179 = 40 := count_composite_step (n := 178) h178 (by norm_num)
  exact h179

private theorem counted_181 : Nat.count Nat.Prime 181 = 41 := by
  have h180 : Nat.count Nat.Prime 180 = 41 := count_prime_step (n := 179) counted_179 (by norm_num)
  have h181 : Nat.count Nat.Prime 181 = 41 := count_composite_step (n := 180) h180 (by norm_num)
  exact h181

private theorem counted_191 : Nat.count Nat.Prime 191 = 42 := by
  have h182 : Nat.count Nat.Prime 182 = 42 := count_prime_step (n := 181) counted_181 (by norm_num)
  have h183 : Nat.count Nat.Prime 183 = 42 := count_composite_step (n := 182) h182 (by norm_num)
  have h184 : Nat.count Nat.Prime 184 = 42 := count_composite_step (n := 183) h183 (by norm_num)
  have h185 : Nat.count Nat.Prime 185 = 42 := count_composite_step (n := 184) h184 (by norm_num)
  have h186 : Nat.count Nat.Prime 186 = 42 := count_composite_step (n := 185) h185 (by norm_num)
  have h187 : Nat.count Nat.Prime 187 = 42 := count_composite_step (n := 186) h186 (by norm_num)
  have h188 : Nat.count Nat.Prime 188 = 42 := count_composite_step (n := 187) h187 (by norm_num)
  have h189 : Nat.count Nat.Prime 189 = 42 := count_composite_step (n := 188) h188 (by norm_num)
  have h190 : Nat.count Nat.Prime 190 = 42 := count_composite_step (n := 189) h189 (by norm_num)
  have h191 : Nat.count Nat.Prime 191 = 42 := count_composite_step (n := 190) h190 (by norm_num)
  exact h191

private theorem counted_193 : Nat.count Nat.Prime 193 = 43 := by
  have h192 : Nat.count Nat.Prime 192 = 43 := count_prime_step (n := 191) counted_191 (by norm_num)
  have h193 : Nat.count Nat.Prime 193 = 43 := count_composite_step (n := 192) h192 (by norm_num)
  exact h193

private theorem counted_197 : Nat.count Nat.Prime 197 = 44 := by
  have h194 : Nat.count Nat.Prime 194 = 44 := count_prime_step (n := 193) counted_193 (by norm_num)
  have h195 : Nat.count Nat.Prime 195 = 44 := count_composite_step (n := 194) h194 (by norm_num)
  have h196 : Nat.count Nat.Prime 196 = 44 := count_composite_step (n := 195) h195 (by norm_num)
  have h197 : Nat.count Nat.Prime 197 = 44 := count_composite_step (n := 196) h196 (by norm_num)
  exact h197

private theorem counted_199 : Nat.count Nat.Prime 199 = 45 := by
  have h198 : Nat.count Nat.Prime 198 = 45 := count_prime_step (n := 197) counted_197 (by norm_num)
  have h199 : Nat.count Nat.Prime 199 = 45 := count_composite_step (n := 198) h198 (by norm_num)
  exact h199

private theorem counted_211 : Nat.count Nat.Prime 211 = 46 := by
  have h200 : Nat.count Nat.Prime 200 = 46 := count_prime_step (n := 199) counted_199 (by norm_num)
  have h201 : Nat.count Nat.Prime 201 = 46 := count_composite_step (n := 200) h200 (by norm_num)
  have h202 : Nat.count Nat.Prime 202 = 46 := count_composite_step (n := 201) h201 (by norm_num)
  have h203 : Nat.count Nat.Prime 203 = 46 := count_composite_step (n := 202) h202 (by norm_num)
  have h204 : Nat.count Nat.Prime 204 = 46 := count_composite_step (n := 203) h203 (by norm_num)
  have h205 : Nat.count Nat.Prime 205 = 46 := count_composite_step (n := 204) h204 (by norm_num)
  have h206 : Nat.count Nat.Prime 206 = 46 := count_composite_step (n := 205) h205 (by norm_num)
  have h207 : Nat.count Nat.Prime 207 = 46 := count_composite_step (n := 206) h206 (by norm_num)
  have h208 : Nat.count Nat.Prime 208 = 46 := count_composite_step (n := 207) h207 (by norm_num)
  have h209 : Nat.count Nat.Prime 209 = 46 := count_composite_step (n := 208) h208 (by norm_num)
  have h210 : Nat.count Nat.Prime 210 = 46 := count_composite_step (n := 209) h209 (by norm_num)
  have h211 : Nat.count Nat.Prime 211 = 46 := count_composite_step (n := 210) h210 (by norm_num)
  exact h211

private theorem counted_223 : Nat.count Nat.Prime 223 = 47 := by
  have h212 : Nat.count Nat.Prime 212 = 47 := count_prime_step (n := 211) counted_211 (by norm_num)
  have h213 : Nat.count Nat.Prime 213 = 47 := count_composite_step (n := 212) h212 (by norm_num)
  have h214 : Nat.count Nat.Prime 214 = 47 := count_composite_step (n := 213) h213 (by norm_num)
  have h215 : Nat.count Nat.Prime 215 = 47 := count_composite_step (n := 214) h214 (by norm_num)
  have h216 : Nat.count Nat.Prime 216 = 47 := count_composite_step (n := 215) h215 (by norm_num)
  have h217 : Nat.count Nat.Prime 217 = 47 := count_composite_step (n := 216) h216 (by norm_num)
  have h218 : Nat.count Nat.Prime 218 = 47 := count_composite_step (n := 217) h217 (by norm_num)
  have h219 : Nat.count Nat.Prime 219 = 47 := count_composite_step (n := 218) h218 (by norm_num)
  have h220 : Nat.count Nat.Prime 220 = 47 := count_composite_step (n := 219) h219 (by norm_num)
  have h221 : Nat.count Nat.Prime 221 = 47 := count_composite_step (n := 220) h220 (by norm_num)
  have h222 : Nat.count Nat.Prime 222 = 47 := count_composite_step (n := 221) h221 (by norm_num)
  have h223 : Nat.count Nat.Prime 223 = 47 := count_composite_step (n := 222) h222 (by norm_num)
  exact h223

private theorem counted_227 : Nat.count Nat.Prime 227 = 48 := by
  have h224 : Nat.count Nat.Prime 224 = 48 := count_prime_step (n := 223) counted_223 (by norm_num)
  have h225 : Nat.count Nat.Prime 225 = 48 := count_composite_step (n := 224) h224 (by norm_num)
  have h226 : Nat.count Nat.Prime 226 = 48 := count_composite_step (n := 225) h225 (by norm_num)
  have h227 : Nat.count Nat.Prime 227 = 48 := count_composite_step (n := 226) h226 (by norm_num)
  exact h227

private theorem counted_229 : Nat.count Nat.Prime 229 = 49 := by
  have h228 : Nat.count Nat.Prime 228 = 49 := count_prime_step (n := 227) counted_227 (by norm_num)
  have h229 : Nat.count Nat.Prime 229 = 49 := count_composite_step (n := 228) h228 (by norm_num)
  exact h229

private theorem counted_233 : Nat.count Nat.Prime 233 = 50 := by
  have h230 : Nat.count Nat.Prime 230 = 50 := count_prime_step (n := 229) counted_229 (by norm_num)
  have h231 : Nat.count Nat.Prime 231 = 50 := count_composite_step (n := 230) h230 (by norm_num)
  have h232 : Nat.count Nat.Prime 232 = 50 := count_composite_step (n := 231) h231 (by norm_num)
  have h233 : Nat.count Nat.Prime 233 = 50 := count_composite_step (n := 232) h232 (by norm_num)
  exact h233

private theorem counted_239 : Nat.count Nat.Prime 239 = 51 := by
  have h234 : Nat.count Nat.Prime 234 = 51 := count_prime_step (n := 233) counted_233 (by norm_num)
  have h235 : Nat.count Nat.Prime 235 = 51 := count_composite_step (n := 234) h234 (by norm_num)
  have h236 : Nat.count Nat.Prime 236 = 51 := count_composite_step (n := 235) h235 (by norm_num)
  have h237 : Nat.count Nat.Prime 237 = 51 := count_composite_step (n := 236) h236 (by norm_num)
  have h238 : Nat.count Nat.Prime 238 = 51 := count_composite_step (n := 237) h237 (by norm_num)
  have h239 : Nat.count Nat.Prime 239 = 51 := count_composite_step (n := 238) h238 (by norm_num)
  exact h239

private theorem counted_241 : Nat.count Nat.Prime 241 = 52 := by
  have h240 : Nat.count Nat.Prime 240 = 52 := count_prime_step (n := 239) counted_239 (by norm_num)
  have h241 : Nat.count Nat.Prime 241 = 52 := count_composite_step (n := 240) h240 (by norm_num)
  exact h241

private theorem counted_251 : Nat.count Nat.Prime 251 = 53 := by
  have h242 : Nat.count Nat.Prime 242 = 53 := count_prime_step (n := 241) counted_241 (by norm_num)
  have h243 : Nat.count Nat.Prime 243 = 53 := count_composite_step (n := 242) h242 (by norm_num)
  have h244 : Nat.count Nat.Prime 244 = 53 := count_composite_step (n := 243) h243 (by norm_num)
  have h245 : Nat.count Nat.Prime 245 = 53 := count_composite_step (n := 244) h244 (by norm_num)
  have h246 : Nat.count Nat.Prime 246 = 53 := count_composite_step (n := 245) h245 (by norm_num)
  have h247 : Nat.count Nat.Prime 247 = 53 := count_composite_step (n := 246) h246 (by norm_num)
  have h248 : Nat.count Nat.Prime 248 = 53 := count_composite_step (n := 247) h247 (by norm_num)
  have h249 : Nat.count Nat.Prime 249 = 53 := count_composite_step (n := 248) h248 (by norm_num)
  have h250 : Nat.count Nat.Prime 250 = 53 := count_composite_step (n := 249) h249 (by norm_num)
  have h251 : Nat.count Nat.Prime 251 = 53 := count_composite_step (n := 250) h250 (by norm_num)
  exact h251

private theorem counted_257 : Nat.count Nat.Prime 257 = 54 := by
  have h252 : Nat.count Nat.Prime 252 = 54 := count_prime_step (n := 251) counted_251 (by norm_num)
  have h253 : Nat.count Nat.Prime 253 = 54 := count_composite_step (n := 252) h252 (by norm_num)
  have h254 : Nat.count Nat.Prime 254 = 54 := count_composite_step (n := 253) h253 (by norm_num)
  have h255 : Nat.count Nat.Prime 255 = 54 := count_composite_step (n := 254) h254 (by norm_num)
  have h256 : Nat.count Nat.Prime 256 = 54 := count_composite_step (n := 255) h255 (by norm_num)
  have h257 : Nat.count Nat.Prime 257 = 54 := count_composite_step (n := 256) h256 (by norm_num)
  exact h257

private theorem counted_263 : Nat.count Nat.Prime 263 = 55 := by
  have h258 : Nat.count Nat.Prime 258 = 55 := count_prime_step (n := 257) counted_257 (by norm_num)
  have h259 : Nat.count Nat.Prime 259 = 55 := count_composite_step (n := 258) h258 (by norm_num)
  have h260 : Nat.count Nat.Prime 260 = 55 := count_composite_step (n := 259) h259 (by norm_num)
  have h261 : Nat.count Nat.Prime 261 = 55 := count_composite_step (n := 260) h260 (by norm_num)
  have h262 : Nat.count Nat.Prime 262 = 55 := count_composite_step (n := 261) h261 (by norm_num)
  have h263 : Nat.count Nat.Prime 263 = 55 := count_composite_step (n := 262) h262 (by norm_num)
  exact h263

private theorem counted_269 : Nat.count Nat.Prime 269 = 56 := by
  have h264 : Nat.count Nat.Prime 264 = 56 := count_prime_step (n := 263) counted_263 (by norm_num)
  have h265 : Nat.count Nat.Prime 265 = 56 := count_composite_step (n := 264) h264 (by norm_num)
  have h266 : Nat.count Nat.Prime 266 = 56 := count_composite_step (n := 265) h265 (by norm_num)
  have h267 : Nat.count Nat.Prime 267 = 56 := count_composite_step (n := 266) h266 (by norm_num)
  have h268 : Nat.count Nat.Prime 268 = 56 := count_composite_step (n := 267) h267 (by norm_num)
  have h269 : Nat.count Nat.Prime 269 = 56 := count_composite_step (n := 268) h268 (by norm_num)
  exact h269

private theorem counted_271 : Nat.count Nat.Prime 271 = 57 := by
  have h270 : Nat.count Nat.Prime 270 = 57 := count_prime_step (n := 269) counted_269 (by norm_num)
  have h271 : Nat.count Nat.Prime 271 = 57 := count_composite_step (n := 270) h270 (by norm_num)
  exact h271

private theorem counted_277 : Nat.count Nat.Prime 277 = 58 := by
  have h272 : Nat.count Nat.Prime 272 = 58 := count_prime_step (n := 271) counted_271 (by norm_num)
  have h273 : Nat.count Nat.Prime 273 = 58 := count_composite_step (n := 272) h272 (by norm_num)
  have h274 : Nat.count Nat.Prime 274 = 58 := count_composite_step (n := 273) h273 (by norm_num)
  have h275 : Nat.count Nat.Prime 275 = 58 := count_composite_step (n := 274) h274 (by norm_num)
  have h276 : Nat.count Nat.Prime 276 = 58 := count_composite_step (n := 275) h275 (by norm_num)
  have h277 : Nat.count Nat.Prime 277 = 58 := count_composite_step (n := 276) h276 (by norm_num)
  exact h277

private theorem counted_281 : Nat.count Nat.Prime 281 = 59 := by
  have h278 : Nat.count Nat.Prime 278 = 59 := count_prime_step (n := 277) counted_277 (by norm_num)
  have h279 : Nat.count Nat.Prime 279 = 59 := count_composite_step (n := 278) h278 (by norm_num)
  have h280 : Nat.count Nat.Prime 280 = 59 := count_composite_step (n := 279) h279 (by norm_num)
  have h281 : Nat.count Nat.Prime 281 = 59 := count_composite_step (n := 280) h280 (by norm_num)
  exact h281

private theorem counted_283 : Nat.count Nat.Prime 283 = 60 := by
  have h282 : Nat.count Nat.Prime 282 = 60 := count_prime_step (n := 281) counted_281 (by norm_num)
  have h283 : Nat.count Nat.Prime 283 = 60 := count_composite_step (n := 282) h282 (by norm_num)
  exact h283

private theorem counted_293 : Nat.count Nat.Prime 293 = 61 := by
  have h284 : Nat.count Nat.Prime 284 = 61 := count_prime_step (n := 283) counted_283 (by norm_num)
  have h285 : Nat.count Nat.Prime 285 = 61 := count_composite_step (n := 284) h284 (by norm_num)
  have h286 : Nat.count Nat.Prime 286 = 61 := count_composite_step (n := 285) h285 (by norm_num)
  have h287 : Nat.count Nat.Prime 287 = 61 := count_composite_step (n := 286) h286 (by norm_num)
  have h288 : Nat.count Nat.Prime 288 = 61 := count_composite_step (n := 287) h287 (by norm_num)
  have h289 : Nat.count Nat.Prime 289 = 61 := count_composite_step (n := 288) h288 (by norm_num)
  have h290 : Nat.count Nat.Prime 290 = 61 := count_composite_step (n := 289) h289 (by norm_num)
  have h291 : Nat.count Nat.Prime 291 = 61 := count_composite_step (n := 290) h290 (by norm_num)
  have h292 : Nat.count Nat.Prime 292 = 61 := count_composite_step (n := 291) h291 (by norm_num)
  have h293 : Nat.count Nat.Prime 293 = 61 := count_composite_step (n := 292) h292 (by norm_num)
  exact h293

private theorem counted_307 : Nat.count Nat.Prime 307 = 62 := by
  have h294 : Nat.count Nat.Prime 294 = 62 := count_prime_step (n := 293) counted_293 (by norm_num)
  have h295 : Nat.count Nat.Prime 295 = 62 := count_composite_step (n := 294) h294 (by norm_num)
  have h296 : Nat.count Nat.Prime 296 = 62 := count_composite_step (n := 295) h295 (by norm_num)
  have h297 : Nat.count Nat.Prime 297 = 62 := count_composite_step (n := 296) h296 (by norm_num)
  have h298 : Nat.count Nat.Prime 298 = 62 := count_composite_step (n := 297) h297 (by norm_num)
  have h299 : Nat.count Nat.Prime 299 = 62 := count_composite_step (n := 298) h298 (by norm_num)
  have h300 : Nat.count Nat.Prime 300 = 62 := count_composite_step (n := 299) h299 (by norm_num)
  have h301 : Nat.count Nat.Prime 301 = 62 := count_composite_step (n := 300) h300 (by norm_num)
  have h302 : Nat.count Nat.Prime 302 = 62 := count_composite_step (n := 301) h301 (by norm_num)
  have h303 : Nat.count Nat.Prime 303 = 62 := count_composite_step (n := 302) h302 (by norm_num)
  have h304 : Nat.count Nat.Prime 304 = 62 := count_composite_step (n := 303) h303 (by norm_num)
  have h305 : Nat.count Nat.Prime 305 = 62 := count_composite_step (n := 304) h304 (by norm_num)
  have h306 : Nat.count Nat.Prime 306 = 62 := count_composite_step (n := 305) h305 (by norm_num)
  have h307 : Nat.count Nat.Prime 307 = 62 := count_composite_step (n := 306) h306 (by norm_num)
  exact h307

private theorem counted_311 : Nat.count Nat.Prime 311 = 63 := by
  have h308 : Nat.count Nat.Prime 308 = 63 := count_prime_step (n := 307) counted_307 (by norm_num)
  have h309 : Nat.count Nat.Prime 309 = 63 := count_composite_step (n := 308) h308 (by norm_num)
  have h310 : Nat.count Nat.Prime 310 = 63 := count_composite_step (n := 309) h309 (by norm_num)
  have h311 : Nat.count Nat.Prime 311 = 63 := count_composite_step (n := 310) h310 (by norm_num)
  exact h311

private theorem counted_313 : Nat.count Nat.Prime 313 = 64 := by
  have h312 : Nat.count Nat.Prime 312 = 64 := count_prime_step (n := 311) counted_311 (by norm_num)
  have h313 : Nat.count Nat.Prime 313 = 64 := count_composite_step (n := 312) h312 (by norm_num)
  exact h313

private theorem counted_317 : Nat.count Nat.Prime 317 = 65 := by
  have h314 : Nat.count Nat.Prime 314 = 65 := count_prime_step (n := 313) counted_313 (by norm_num)
  have h315 : Nat.count Nat.Prime 315 = 65 := count_composite_step (n := 314) h314 (by norm_num)
  have h316 : Nat.count Nat.Prime 316 = 65 := count_composite_step (n := 315) h315 (by norm_num)
  have h317 : Nat.count Nat.Prime 317 = 65 := count_composite_step (n := 316) h316 (by norm_num)
  exact h317

private theorem counted_331 : Nat.count Nat.Prime 331 = 66 := by
  have h318 : Nat.count Nat.Prime 318 = 66 := count_prime_step (n := 317) counted_317 (by norm_num)
  have h319 : Nat.count Nat.Prime 319 = 66 := count_composite_step (n := 318) h318 (by norm_num)
  have h320 : Nat.count Nat.Prime 320 = 66 := count_composite_step (n := 319) h319 (by norm_num)
  have h321 : Nat.count Nat.Prime 321 = 66 := count_composite_step (n := 320) h320 (by norm_num)
  have h322 : Nat.count Nat.Prime 322 = 66 := count_composite_step (n := 321) h321 (by norm_num)
  have h323 : Nat.count Nat.Prime 323 = 66 := count_composite_step (n := 322) h322 (by norm_num)
  have h324 : Nat.count Nat.Prime 324 = 66 := count_composite_step (n := 323) h323 (by norm_num)
  have h325 : Nat.count Nat.Prime 325 = 66 := count_composite_step (n := 324) h324 (by norm_num)
  have h326 : Nat.count Nat.Prime 326 = 66 := count_composite_step (n := 325) h325 (by norm_num)
  have h327 : Nat.count Nat.Prime 327 = 66 := count_composite_step (n := 326) h326 (by norm_num)
  have h328 : Nat.count Nat.Prime 328 = 66 := count_composite_step (n := 327) h327 (by norm_num)
  have h329 : Nat.count Nat.Prime 329 = 66 := count_composite_step (n := 328) h328 (by norm_num)
  have h330 : Nat.count Nat.Prime 330 = 66 := count_composite_step (n := 329) h329 (by norm_num)
  have h331 : Nat.count Nat.Prime 331 = 66 := count_composite_step (n := 330) h330 (by norm_num)
  exact h331

private theorem counted_337 : Nat.count Nat.Prime 337 = 67 := by
  have h332 : Nat.count Nat.Prime 332 = 67 := count_prime_step (n := 331) counted_331 (by norm_num)
  have h333 : Nat.count Nat.Prime 333 = 67 := count_composite_step (n := 332) h332 (by norm_num)
  have h334 : Nat.count Nat.Prime 334 = 67 := count_composite_step (n := 333) h333 (by norm_num)
  have h335 : Nat.count Nat.Prime 335 = 67 := count_composite_step (n := 334) h334 (by norm_num)
  have h336 : Nat.count Nat.Prime 336 = 67 := count_composite_step (n := 335) h335 (by norm_num)
  have h337 : Nat.count Nat.Prime 337 = 67 := count_composite_step (n := 336) h336 (by norm_num)
  exact h337

private theorem counted_347 : Nat.count Nat.Prime 347 = 68 := by
  have h338 : Nat.count Nat.Prime 338 = 68 := count_prime_step (n := 337) counted_337 (by norm_num)
  have h339 : Nat.count Nat.Prime 339 = 68 := count_composite_step (n := 338) h338 (by norm_num)
  have h340 : Nat.count Nat.Prime 340 = 68 := count_composite_step (n := 339) h339 (by norm_num)
  have h341 : Nat.count Nat.Prime 341 = 68 := count_composite_step (n := 340) h340 (by norm_num)
  have h342 : Nat.count Nat.Prime 342 = 68 := count_composite_step (n := 341) h341 (by norm_num)
  have h343 : Nat.count Nat.Prime 343 = 68 := count_composite_step (n := 342) h342 (by norm_num)
  have h344 : Nat.count Nat.Prime 344 = 68 := count_composite_step (n := 343) h343 (by norm_num)
  have h345 : Nat.count Nat.Prime 345 = 68 := count_composite_step (n := 344) h344 (by norm_num)
  have h346 : Nat.count Nat.Prime 346 = 68 := count_composite_step (n := 345) h345 (by norm_num)
  have h347 : Nat.count Nat.Prime 347 = 68 := count_composite_step (n := 346) h346 (by norm_num)
  exact h347

private theorem counted_349 : Nat.count Nat.Prime 349 = 69 := by
  have h348 : Nat.count Nat.Prime 348 = 69 := count_prime_step (n := 347) counted_347 (by norm_num)
  have h349 : Nat.count Nat.Prime 349 = 69 := count_composite_step (n := 348) h348 (by norm_num)
  exact h349

private theorem counted_353 : Nat.count Nat.Prime 353 = 70 := by
  have h350 : Nat.count Nat.Prime 350 = 70 := count_prime_step (n := 349) counted_349 (by norm_num)
  have h351 : Nat.count Nat.Prime 351 = 70 := count_composite_step (n := 350) h350 (by norm_num)
  have h352 : Nat.count Nat.Prime 352 = 70 := count_composite_step (n := 351) h351 (by norm_num)
  have h353 : Nat.count Nat.Prime 353 = 70 := count_composite_step (n := 352) h352 (by norm_num)
  exact h353

private theorem counted_359 : Nat.count Nat.Prime 359 = 71 := by
  have h354 : Nat.count Nat.Prime 354 = 71 := count_prime_step (n := 353) counted_353 (by norm_num)
  have h355 : Nat.count Nat.Prime 355 = 71 := count_composite_step (n := 354) h354 (by norm_num)
  have h356 : Nat.count Nat.Prime 356 = 71 := count_composite_step (n := 355) h355 (by norm_num)
  have h357 : Nat.count Nat.Prime 357 = 71 := count_composite_step (n := 356) h356 (by norm_num)
  have h358 : Nat.count Nat.Prime 358 = 71 := count_composite_step (n := 357) h357 (by norm_num)
  have h359 : Nat.count Nat.Prime 359 = 71 := count_composite_step (n := 358) h358 (by norm_num)
  exact h359

private theorem counted_367 : Nat.count Nat.Prime 367 = 72 := by
  have h360 : Nat.count Nat.Prime 360 = 72 := count_prime_step (n := 359) counted_359 (by norm_num)
  have h361 : Nat.count Nat.Prime 361 = 72 := count_composite_step (n := 360) h360 (by norm_num)
  have h362 : Nat.count Nat.Prime 362 = 72 := count_composite_step (n := 361) h361 (by norm_num)
  have h363 : Nat.count Nat.Prime 363 = 72 := count_composite_step (n := 362) h362 (by norm_num)
  have h364 : Nat.count Nat.Prime 364 = 72 := count_composite_step (n := 363) h363 (by norm_num)
  have h365 : Nat.count Nat.Prime 365 = 72 := count_composite_step (n := 364) h364 (by norm_num)
  have h366 : Nat.count Nat.Prime 366 = 72 := count_composite_step (n := 365) h365 (by norm_num)
  have h367 : Nat.count Nat.Prime 367 = 72 := count_composite_step (n := 366) h366 (by norm_num)
  exact h367

private theorem counted_373 : Nat.count Nat.Prime 373 = 73 := by
  have h368 : Nat.count Nat.Prime 368 = 73 := count_prime_step (n := 367) counted_367 (by norm_num)
  have h369 : Nat.count Nat.Prime 369 = 73 := count_composite_step (n := 368) h368 (by norm_num)
  have h370 : Nat.count Nat.Prime 370 = 73 := count_composite_step (n := 369) h369 (by norm_num)
  have h371 : Nat.count Nat.Prime 371 = 73 := count_composite_step (n := 370) h370 (by norm_num)
  have h372 : Nat.count Nat.Prime 372 = 73 := count_composite_step (n := 371) h371 (by norm_num)
  have h373 : Nat.count Nat.Prime 373 = 73 := count_composite_step (n := 372) h372 (by norm_num)
  exact h373

private theorem counted_379 : Nat.count Nat.Prime 379 = 74 := by
  have h374 : Nat.count Nat.Prime 374 = 74 := count_prime_step (n := 373) counted_373 (by norm_num)
  have h375 : Nat.count Nat.Prime 375 = 74 := count_composite_step (n := 374) h374 (by norm_num)
  have h376 : Nat.count Nat.Prime 376 = 74 := count_composite_step (n := 375) h375 (by norm_num)
  have h377 : Nat.count Nat.Prime 377 = 74 := count_composite_step (n := 376) h376 (by norm_num)
  have h378 : Nat.count Nat.Prime 378 = 74 := count_composite_step (n := 377) h377 (by norm_num)
  have h379 : Nat.count Nat.Prime 379 = 74 := count_composite_step (n := 378) h378 (by norm_num)
  exact h379

private theorem counted_383 : Nat.count Nat.Prime 383 = 75 := by
  have h380 : Nat.count Nat.Prime 380 = 75 := count_prime_step (n := 379) counted_379 (by norm_num)
  have h381 : Nat.count Nat.Prime 381 = 75 := count_composite_step (n := 380) h380 (by norm_num)
  have h382 : Nat.count Nat.Prime 382 = 75 := count_composite_step (n := 381) h381 (by norm_num)
  have h383 : Nat.count Nat.Prime 383 = 75 := count_composite_step (n := 382) h382 (by norm_num)
  exact h383

private theorem counted_389 : Nat.count Nat.Prime 389 = 76 := by
  have h384 : Nat.count Nat.Prime 384 = 76 := count_prime_step (n := 383) counted_383 (by norm_num)
  have h385 : Nat.count Nat.Prime 385 = 76 := count_composite_step (n := 384) h384 (by norm_num)
  have h386 : Nat.count Nat.Prime 386 = 76 := count_composite_step (n := 385) h385 (by norm_num)
  have h387 : Nat.count Nat.Prime 387 = 76 := count_composite_step (n := 386) h386 (by norm_num)
  have h388 : Nat.count Nat.Prime 388 = 76 := count_composite_step (n := 387) h387 (by norm_num)
  have h389 : Nat.count Nat.Prime 389 = 76 := count_composite_step (n := 388) h388 (by norm_num)
  exact h389

private theorem counted_397 : Nat.count Nat.Prime 397 = 77 := by
  have h390 : Nat.count Nat.Prime 390 = 77 := count_prime_step (n := 389) counted_389 (by norm_num)
  have h391 : Nat.count Nat.Prime 391 = 77 := count_composite_step (n := 390) h390 (by norm_num)
  have h392 : Nat.count Nat.Prime 392 = 77 := count_composite_step (n := 391) h391 (by norm_num)
  have h393 : Nat.count Nat.Prime 393 = 77 := count_composite_step (n := 392) h392 (by norm_num)
  have h394 : Nat.count Nat.Prime 394 = 77 := count_composite_step (n := 393) h393 (by norm_num)
  have h395 : Nat.count Nat.Prime 395 = 77 := count_composite_step (n := 394) h394 (by norm_num)
  have h396 : Nat.count Nat.Prime 396 = 77 := count_composite_step (n := 395) h395 (by norm_num)
  have h397 : Nat.count Nat.Prime 397 = 77 := count_composite_step (n := 396) h396 (by norm_num)
  exact h397

private theorem counted_401 : Nat.count Nat.Prime 401 = 78 := by
  have h398 : Nat.count Nat.Prime 398 = 78 := count_prime_step (n := 397) counted_397 (by norm_num)
  have h399 : Nat.count Nat.Prime 399 = 78 := count_composite_step (n := 398) h398 (by norm_num)
  have h400 : Nat.count Nat.Prime 400 = 78 := count_composite_step (n := 399) h399 (by norm_num)
  have h401 : Nat.count Nat.Prime 401 = 78 := count_composite_step (n := 400) h400 (by norm_num)
  exact h401

private theorem counted_409 : Nat.count Nat.Prime 409 = 79 := by
  have h402 : Nat.count Nat.Prime 402 = 79 := count_prime_step (n := 401) counted_401 (by norm_num)
  have h403 : Nat.count Nat.Prime 403 = 79 := count_composite_step (n := 402) h402 (by norm_num)
  have h404 : Nat.count Nat.Prime 404 = 79 := count_composite_step (n := 403) h403 (by norm_num)
  have h405 : Nat.count Nat.Prime 405 = 79 := count_composite_step (n := 404) h404 (by norm_num)
  have h406 : Nat.count Nat.Prime 406 = 79 := count_composite_step (n := 405) h405 (by norm_num)
  have h407 : Nat.count Nat.Prime 407 = 79 := count_composite_step (n := 406) h406 (by norm_num)
  have h408 : Nat.count Nat.Prime 408 = 79 := count_composite_step (n := 407) h407 (by norm_num)
  have h409 : Nat.count Nat.Prime 409 = 79 := count_composite_step (n := 408) h408 (by norm_num)
  exact h409

private theorem counted_419 : Nat.count Nat.Prime 419 = 80 := by
  have h410 : Nat.count Nat.Prime 410 = 80 := count_prime_step (n := 409) counted_409 (by norm_num)
  have h411 : Nat.count Nat.Prime 411 = 80 := count_composite_step (n := 410) h410 (by norm_num)
  have h412 : Nat.count Nat.Prime 412 = 80 := count_composite_step (n := 411) h411 (by norm_num)
  have h413 : Nat.count Nat.Prime 413 = 80 := count_composite_step (n := 412) h412 (by norm_num)
  have h414 : Nat.count Nat.Prime 414 = 80 := count_composite_step (n := 413) h413 (by norm_num)
  have h415 : Nat.count Nat.Prime 415 = 80 := count_composite_step (n := 414) h414 (by norm_num)
  have h416 : Nat.count Nat.Prime 416 = 80 := count_composite_step (n := 415) h415 (by norm_num)
  have h417 : Nat.count Nat.Prime 417 = 80 := count_composite_step (n := 416) h416 (by norm_num)
  have h418 : Nat.count Nat.Prime 418 = 80 := count_composite_step (n := 417) h417 (by norm_num)
  have h419 : Nat.count Nat.Prime 419 = 80 := count_composite_step (n := 418) h418 (by norm_num)
  exact h419

private theorem counted_421 : Nat.count Nat.Prime 421 = 81 := by
  have h420 : Nat.count Nat.Prime 420 = 81 := count_prime_step (n := 419) counted_419 (by norm_num)
  have h421 : Nat.count Nat.Prime 421 = 81 := count_composite_step (n := 420) h420 (by norm_num)
  exact h421

private theorem counted_431 : Nat.count Nat.Prime 431 = 82 := by
  have h422 : Nat.count Nat.Prime 422 = 82 := count_prime_step (n := 421) counted_421 (by norm_num)
  have h423 : Nat.count Nat.Prime 423 = 82 := count_composite_step (n := 422) h422 (by norm_num)
  have h424 : Nat.count Nat.Prime 424 = 82 := count_composite_step (n := 423) h423 (by norm_num)
  have h425 : Nat.count Nat.Prime 425 = 82 := count_composite_step (n := 424) h424 (by norm_num)
  have h426 : Nat.count Nat.Prime 426 = 82 := count_composite_step (n := 425) h425 (by norm_num)
  have h427 : Nat.count Nat.Prime 427 = 82 := count_composite_step (n := 426) h426 (by norm_num)
  have h428 : Nat.count Nat.Prime 428 = 82 := count_composite_step (n := 427) h427 (by norm_num)
  have h429 : Nat.count Nat.Prime 429 = 82 := count_composite_step (n := 428) h428 (by norm_num)
  have h430 : Nat.count Nat.Prime 430 = 82 := count_composite_step (n := 429) h429 (by norm_num)
  have h431 : Nat.count Nat.Prime 431 = 82 := count_composite_step (n := 430) h430 (by norm_num)
  exact h431

private theorem counted_433 : Nat.count Nat.Prime 433 = 83 := by
  have h432 : Nat.count Nat.Prime 432 = 83 := count_prime_step (n := 431) counted_431 (by norm_num)
  have h433 : Nat.count Nat.Prime 433 = 83 := count_composite_step (n := 432) h432 (by norm_num)
  exact h433

private theorem counted_439 : Nat.count Nat.Prime 439 = 84 := by
  have h434 : Nat.count Nat.Prime 434 = 84 := count_prime_step (n := 433) counted_433 (by norm_num)
  have h435 : Nat.count Nat.Prime 435 = 84 := count_composite_step (n := 434) h434 (by norm_num)
  have h436 : Nat.count Nat.Prime 436 = 84 := count_composite_step (n := 435) h435 (by norm_num)
  have h437 : Nat.count Nat.Prime 437 = 84 := count_composite_step (n := 436) h436 (by norm_num)
  have h438 : Nat.count Nat.Prime 438 = 84 := count_composite_step (n := 437) h437 (by norm_num)
  have h439 : Nat.count Nat.Prime 439 = 84 := count_composite_step (n := 438) h438 (by norm_num)
  exact h439

private theorem counted_443 : Nat.count Nat.Prime 443 = 85 := by
  have h440 : Nat.count Nat.Prime 440 = 85 := count_prime_step (n := 439) counted_439 (by norm_num)
  have h441 : Nat.count Nat.Prime 441 = 85 := count_composite_step (n := 440) h440 (by norm_num)
  have h442 : Nat.count Nat.Prime 442 = 85 := count_composite_step (n := 441) h441 (by norm_num)
  have h443 : Nat.count Nat.Prime 443 = 85 := count_composite_step (n := 442) h442 (by norm_num)
  exact h443

private theorem counted_449 : Nat.count Nat.Prime 449 = 86 := by
  have h444 : Nat.count Nat.Prime 444 = 86 := count_prime_step (n := 443) counted_443 (by norm_num)
  have h445 : Nat.count Nat.Prime 445 = 86 := count_composite_step (n := 444) h444 (by norm_num)
  have h446 : Nat.count Nat.Prime 446 = 86 := count_composite_step (n := 445) h445 (by norm_num)
  have h447 : Nat.count Nat.Prime 447 = 86 := count_composite_step (n := 446) h446 (by norm_num)
  have h448 : Nat.count Nat.Prime 448 = 86 := count_composite_step (n := 447) h447 (by norm_num)
  have h449 : Nat.count Nat.Prime 449 = 86 := count_composite_step (n := 448) h448 (by norm_num)
  exact h449

private theorem counted_457 : Nat.count Nat.Prime 457 = 87 := by
  have h450 : Nat.count Nat.Prime 450 = 87 := count_prime_step (n := 449) counted_449 (by norm_num)
  have h451 : Nat.count Nat.Prime 451 = 87 := count_composite_step (n := 450) h450 (by norm_num)
  have h452 : Nat.count Nat.Prime 452 = 87 := count_composite_step (n := 451) h451 (by norm_num)
  have h453 : Nat.count Nat.Prime 453 = 87 := count_composite_step (n := 452) h452 (by norm_num)
  have h454 : Nat.count Nat.Prime 454 = 87 := count_composite_step (n := 453) h453 (by norm_num)
  have h455 : Nat.count Nat.Prime 455 = 87 := count_composite_step (n := 454) h454 (by norm_num)
  have h456 : Nat.count Nat.Prime 456 = 87 := count_composite_step (n := 455) h455 (by norm_num)
  have h457 : Nat.count Nat.Prime 457 = 87 := count_composite_step (n := 456) h456 (by norm_num)
  exact h457

private theorem counted_461 : Nat.count Nat.Prime 461 = 88 := by
  have h458 : Nat.count Nat.Prime 458 = 88 := count_prime_step (n := 457) counted_457 (by norm_num)
  have h459 : Nat.count Nat.Prime 459 = 88 := count_composite_step (n := 458) h458 (by norm_num)
  have h460 : Nat.count Nat.Prime 460 = 88 := count_composite_step (n := 459) h459 (by norm_num)
  have h461 : Nat.count Nat.Prime 461 = 88 := count_composite_step (n := 460) h460 (by norm_num)
  exact h461

private theorem counted_463 : Nat.count Nat.Prime 463 = 89 := by
  have h462 : Nat.count Nat.Prime 462 = 89 := count_prime_step (n := 461) counted_461 (by norm_num)
  have h463 : Nat.count Nat.Prime 463 = 89 := count_composite_step (n := 462) h462 (by norm_num)
  exact h463

private theorem counted_467 : Nat.count Nat.Prime 467 = 90 := by
  have h464 : Nat.count Nat.Prime 464 = 90 := count_prime_step (n := 463) counted_463 (by norm_num)
  have h465 : Nat.count Nat.Prime 465 = 90 := count_composite_step (n := 464) h464 (by norm_num)
  have h466 : Nat.count Nat.Prime 466 = 90 := count_composite_step (n := 465) h465 (by norm_num)
  have h467 : Nat.count Nat.Prime 467 = 90 := count_composite_step (n := 466) h466 (by norm_num)
  exact h467

private theorem counted_479 : Nat.count Nat.Prime 479 = 91 := by
  have h468 : Nat.count Nat.Prime 468 = 91 := count_prime_step (n := 467) counted_467 (by norm_num)
  have h469 : Nat.count Nat.Prime 469 = 91 := count_composite_step (n := 468) h468 (by norm_num)
  have h470 : Nat.count Nat.Prime 470 = 91 := count_composite_step (n := 469) h469 (by norm_num)
  have h471 : Nat.count Nat.Prime 471 = 91 := count_composite_step (n := 470) h470 (by norm_num)
  have h472 : Nat.count Nat.Prime 472 = 91 := count_composite_step (n := 471) h471 (by norm_num)
  have h473 : Nat.count Nat.Prime 473 = 91 := count_composite_step (n := 472) h472 (by norm_num)
  have h474 : Nat.count Nat.Prime 474 = 91 := count_composite_step (n := 473) h473 (by norm_num)
  have h475 : Nat.count Nat.Prime 475 = 91 := count_composite_step (n := 474) h474 (by norm_num)
  have h476 : Nat.count Nat.Prime 476 = 91 := count_composite_step (n := 475) h475 (by norm_num)
  have h477 : Nat.count Nat.Prime 477 = 91 := count_composite_step (n := 476) h476 (by norm_num)
  have h478 : Nat.count Nat.Prime 478 = 91 := count_composite_step (n := 477) h477 (by norm_num)
  have h479 : Nat.count Nat.Prime 479 = 91 := count_composite_step (n := 478) h478 (by norm_num)
  exact h479

private theorem counted_487 : Nat.count Nat.Prime 487 = 92 := by
  have h480 : Nat.count Nat.Prime 480 = 92 := count_prime_step (n := 479) counted_479 (by norm_num)
  have h481 : Nat.count Nat.Prime 481 = 92 := count_composite_step (n := 480) h480 (by norm_num)
  have h482 : Nat.count Nat.Prime 482 = 92 := count_composite_step (n := 481) h481 (by norm_num)
  have h483 : Nat.count Nat.Prime 483 = 92 := count_composite_step (n := 482) h482 (by norm_num)
  have h484 : Nat.count Nat.Prime 484 = 92 := count_composite_step (n := 483) h483 (by norm_num)
  have h485 : Nat.count Nat.Prime 485 = 92 := count_composite_step (n := 484) h484 (by norm_num)
  have h486 : Nat.count Nat.Prime 486 = 92 := count_composite_step (n := 485) h485 (by norm_num)
  have h487 : Nat.count Nat.Prime 487 = 92 := count_composite_step (n := 486) h486 (by norm_num)
  exact h487

private theorem counted_491 : Nat.count Nat.Prime 491 = 93 := by
  have h488 : Nat.count Nat.Prime 488 = 93 := count_prime_step (n := 487) counted_487 (by norm_num)
  have h489 : Nat.count Nat.Prime 489 = 93 := count_composite_step (n := 488) h488 (by norm_num)
  have h490 : Nat.count Nat.Prime 490 = 93 := count_composite_step (n := 489) h489 (by norm_num)
  have h491 : Nat.count Nat.Prime 491 = 93 := count_composite_step (n := 490) h490 (by norm_num)
  exact h491

private theorem counted_499 : Nat.count Nat.Prime 499 = 94 := by
  have h492 : Nat.count Nat.Prime 492 = 94 := count_prime_step (n := 491) counted_491 (by norm_num)
  have h493 : Nat.count Nat.Prime 493 = 94 := count_composite_step (n := 492) h492 (by norm_num)
  have h494 : Nat.count Nat.Prime 494 = 94 := count_composite_step (n := 493) h493 (by norm_num)
  have h495 : Nat.count Nat.Prime 495 = 94 := count_composite_step (n := 494) h494 (by norm_num)
  have h496 : Nat.count Nat.Prime 496 = 94 := count_composite_step (n := 495) h495 (by norm_num)
  have h497 : Nat.count Nat.Prime 497 = 94 := count_composite_step (n := 496) h496 (by norm_num)
  have h498 : Nat.count Nat.Prime 498 = 94 := count_composite_step (n := 497) h497 (by norm_num)
  have h499 : Nat.count Nat.Prime 499 = 94 := count_composite_step (n := 498) h498 (by norm_num)
  exact h499

private theorem counted_503 : Nat.count Nat.Prime 503 = 95 := by
  have h500 : Nat.count Nat.Prime 500 = 95 := count_prime_step (n := 499) counted_499 (by norm_num)
  have h501 : Nat.count Nat.Prime 501 = 95 := count_composite_step (n := 500) h500 (by norm_num)
  have h502 : Nat.count Nat.Prime 502 = 95 := count_composite_step (n := 501) h501 (by norm_num)
  have h503 : Nat.count Nat.Prime 503 = 95 := count_composite_step (n := 502) h502 (by norm_num)
  exact h503

private theorem counted_509 : Nat.count Nat.Prime 509 = 96 := by
  have h504 : Nat.count Nat.Prime 504 = 96 := count_prime_step (n := 503) counted_503 (by norm_num)
  have h505 : Nat.count Nat.Prime 505 = 96 := count_composite_step (n := 504) h504 (by norm_num)
  have h506 : Nat.count Nat.Prime 506 = 96 := count_composite_step (n := 505) h505 (by norm_num)
  have h507 : Nat.count Nat.Prime 507 = 96 := count_composite_step (n := 506) h506 (by norm_num)
  have h508 : Nat.count Nat.Prime 508 = 96 := count_composite_step (n := 507) h507 (by norm_num)
  have h509 : Nat.count Nat.Prime 509 = 96 := count_composite_step (n := 508) h508 (by norm_num)
  exact h509

private theorem counted_521 : Nat.count Nat.Prime 521 = 97 := by
  have h510 : Nat.count Nat.Prime 510 = 97 := count_prime_step (n := 509) counted_509 (by norm_num)
  have h511 : Nat.count Nat.Prime 511 = 97 := count_composite_step (n := 510) h510 (by norm_num)
  have h512 : Nat.count Nat.Prime 512 = 97 := count_composite_step (n := 511) h511 (by norm_num)
  have h513 : Nat.count Nat.Prime 513 = 97 := count_composite_step (n := 512) h512 (by norm_num)
  have h514 : Nat.count Nat.Prime 514 = 97 := count_composite_step (n := 513) h513 (by norm_num)
  have h515 : Nat.count Nat.Prime 515 = 97 := count_composite_step (n := 514) h514 (by norm_num)
  have h516 : Nat.count Nat.Prime 516 = 97 := count_composite_step (n := 515) h515 (by norm_num)
  have h517 : Nat.count Nat.Prime 517 = 97 := count_composite_step (n := 516) h516 (by norm_num)
  have h518 : Nat.count Nat.Prime 518 = 97 := count_composite_step (n := 517) h517 (by norm_num)
  have h519 : Nat.count Nat.Prime 519 = 97 := count_composite_step (n := 518) h518 (by norm_num)
  have h520 : Nat.count Nat.Prime 520 = 97 := count_composite_step (n := 519) h519 (by norm_num)
  have h521 : Nat.count Nat.Prime 521 = 97 := count_composite_step (n := 520) h520 (by norm_num)
  exact h521

private theorem counted_523 : Nat.count Nat.Prime 523 = 98 := by
  have h522 : Nat.count Nat.Prime 522 = 98 := count_prime_step (n := 521) counted_521 (by norm_num)
  have h523 : Nat.count Nat.Prime 523 = 98 := count_composite_step (n := 522) h522 (by norm_num)
  exact h523

private theorem counted_541 : Nat.count Nat.Prime 541 = 99 := by
  have h524 : Nat.count Nat.Prime 524 = 99 := count_prime_step (n := 523) counted_523 (by norm_num)
  have h525 : Nat.count Nat.Prime 525 = 99 := count_composite_step (n := 524) h524 (by norm_num)
  have h526 : Nat.count Nat.Prime 526 = 99 := count_composite_step (n := 525) h525 (by norm_num)
  have h527 : Nat.count Nat.Prime 527 = 99 := count_composite_step (n := 526) h526 (by norm_num)
  have h528 : Nat.count Nat.Prime 528 = 99 := count_composite_step (n := 527) h527 (by norm_num)
  have h529 : Nat.count Nat.Prime 529 = 99 := count_composite_step (n := 528) h528 (by norm_num)
  have h530 : Nat.count Nat.Prime 530 = 99 := count_composite_step (n := 529) h529 (by norm_num)
  have h531 : Nat.count Nat.Prime 531 = 99 := count_composite_step (n := 530) h530 (by norm_num)
  have h532 : Nat.count Nat.Prime 532 = 99 := count_composite_step (n := 531) h531 (by norm_num)
  have h533 : Nat.count Nat.Prime 533 = 99 := count_composite_step (n := 532) h532 (by norm_num)
  have h534 : Nat.count Nat.Prime 534 = 99 := count_composite_step (n := 533) h533 (by norm_num)
  have h535 : Nat.count Nat.Prime 535 = 99 := count_composite_step (n := 534) h534 (by norm_num)
  have h536 : Nat.count Nat.Prime 536 = 99 := count_composite_step (n := 535) h535 (by norm_num)
  have h537 : Nat.count Nat.Prime 537 = 99 := count_composite_step (n := 536) h536 (by norm_num)
  have h538 : Nat.count Nat.Prime 538 = 99 := count_composite_step (n := 537) h537 (by norm_num)
  have h539 : Nat.count Nat.Prime 539 = 99 := count_composite_step (n := 538) h538 (by norm_num)
  have h540 : Nat.count Nat.Prime 540 = 99 := count_composite_step (n := 539) h539 (by norm_num)
  have h541 : Nat.count Nat.Prime 541 = 99 := count_composite_step (n := 540) h540 (by norm_num)
  exact h541

private theorem prime_at {i q : ℕ} (hq : q.Prime) (h : Nat.count Nat.Prime q = i-1) : pr i = q := by
  unfold pr
  rw [← h]
  exact Nat.nth_count hq



private def hasPrefixPrime (n : ℕ) : Prop :=
  ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧
    (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime


private theorem row_1 : hasPrefixPrime 1 := by
  unfold hasPrefixPrime
  rw [show pr 1 = 2 from prime_at (by norm_num) counted_2]
  have hd : (Nat.digits 10 2).length = 1 := by decide
  rw [hd]
  exact ⟨0, by decide, witnessPrime_1⟩

private theorem row_2 : hasPrefixPrime 2 := by
  unfold hasPrefixPrime
  rw [show pr 2 = 3 from prime_at (by norm_num) counted_3]
  have hd : (Nat.digits 10 3).length = 1 := by decide
  rw [hd]
  exact ⟨7, by decide, witnessPrime_2⟩

private theorem row_3 : hasPrefixPrime 3 := by
  unfold hasPrefixPrime
  rw [show pr 3 = 5 from prime_at (by norm_num) counted_5]
  have hd : (Nat.digits 10 5).length = 1 := by decide
  rw [hd]
  exact ⟨77, by decide, witnessPrime_3⟩

private theorem row_4 : hasPrefixPrime 4 := by
  unfold hasPrefixPrime
  rw [show pr 4 = 7 from prime_at (by norm_num) counted_7]
  have hd : (Nat.digits 10 7).length = 1 := by decide
  rw [hd]
  exact ⟨681, by decide, witnessPrime_4⟩

private theorem row_5 : hasPrefixPrime 5 := by
  unfold hasPrefixPrime
  rw [show pr 5 = 11 from prime_at (by norm_num) counted_11]
  have hd : (Nat.digits 10 11).length = 2 := by decide
  rw [hd]
  exact ⟨777, by decide, witnessPrime_5⟩

private theorem row_6 : hasPrefixPrime 6 := by
  unfold hasPrefixPrime
  rw [show pr 6 = 13 from prime_at (by norm_num) counted_13]
  have hd : (Nat.digits 10 13).length = 2 := by decide
  rw [hd]
  exact ⟨3121, by decide, witnessPrime_6⟩

private theorem row_7 : hasPrefixPrime 7 := by
  unfold hasPrefixPrime
  rw [show pr 7 = 17 from prime_at (by norm_num) counted_17]
  have hd : (Nat.digits 10 17).length = 2 := by decide
  rw [hd]
  exact ⟨69473, by decide, witnessPrime_7⟩

private theorem row_8 : hasPrefixPrime 8 := by
  unfold hasPrefixPrime
  rw [show pr 8 = 19 from prime_at (by norm_num) counted_19]
  have hd : (Nat.digits 10 19).length = 2 := by decide
  rw [hd]
  exact ⟨529729, by decide, witnessPrime_8⟩

private theorem row_9 : hasPrefixPrime 9 := by
  unfold hasPrefixPrime
  rw [show pr 9 = 23 from prime_at (by norm_num) counted_23]
  have hd : (Nat.digits 10 23).length = 2 := by decide
  rw [hd]
  exact ⟨686721, by decide, witnessPrime_9⟩

private theorem row_10 : hasPrefixPrime 10 := by
  unfold hasPrefixPrime
  rw [show pr 10 = 29 from prime_at (by norm_num) counted_29]
  have hd : (Nat.digits 10 29).length = 2 := by decide
  rw [hd]
  exact ⟨10846977, by decide, witnessPrime_10⟩

private theorem row_11 : hasPrefixPrime 11 := by
  unfold hasPrefixPrime
  rw [show pr 11 = 31 from prime_at (by norm_num) counted_31]
  have hd : (Nat.digits 10 31).length = 2 := by decide
  rw [hd]
  exact ⟨4295169, by decide, witnessPrime_11⟩

private theorem row_12 : hasPrefixPrime 12 := by
  unfold hasPrefixPrime
  rw [show pr 12 = 37 from prime_at (by norm_num) counted_37]
  have hd : (Nat.digits 10 37).length = 2 := by decide
  rw [hd]
  exact ⟨440929281, by decide, witnessPrime_12⟩

private theorem row_13 : hasPrefixPrime 13 := by
  unfold hasPrefixPrime
  rw [show pr 13 = 41 from prime_at (by norm_num) counted_41]
  have hd : (Nat.digits 10 41).length = 2 := by decide
  rw [hd]
  exact ⟨23168604161, by decide, witnessPrime_13⟩

private theorem row_14 : hasPrefixPrime 14 := by
  unfold hasPrefixPrime
  rw [show pr 14 = 43 from prime_at (by norm_num) counted_43]
  have hd : (Nat.digits 10 43).length = 2 := by decide
  rw [hd]
  exact ⟨808666419201, by decide, witnessPrime_14⟩

private theorem row_15 : hasPrefixPrime 15 := by
  unfold hasPrefixPrime
  rw [show pr 15 = 47 from prime_at (by norm_num) counted_47]
  have hd : (Nat.digits 10 47).length = 2 := by decide
  rw [hd]
  exact ⟨4989023199233, by decide, witnessPrime_15⟩

private theorem row_16 : hasPrefixPrime 16 := by
  unfold hasPrefixPrime
  rw [show pr 16 = 53 from prime_at (by norm_num) counted_53]
  have hd : (Nat.digits 10 53).length = 2 := by decide
  rw [hd]
  exact ⟨17238231924737, by decide, witnessPrime_16⟩

private theorem row_17 : hasPrefixPrime 17 := by
  unfold hasPrefixPrime
  rw [show pr 17 = 59 from prime_at (by norm_num) counted_59]
  have hd : (Nat.digits 10 59).length = 2 := by decide
  rw [hd]
  exact ⟨109745109237761, by decide, witnessPrime_17⟩

private theorem row_18 : hasPrefixPrime 18 := by
  unfold hasPrefixPrime
  rw [show pr 18 = 61 from prime_at (by norm_num) counted_61]
  have hd : (Nat.digits 10 61).length = 2 := by decide
  rw [hd]
  exact ⟨9807898716864513, by decide, witnessPrime_18⟩

private theorem row_19 : hasPrefixPrime 19 := by
  unfold hasPrefixPrime
  rw [show pr 19 = 67 from prime_at (by norm_num) counted_67]
  have hd : (Nat.digits 10 67).length = 2 := by decide
  rw [hd]
  exact ⟨82421038819966977, by decide, witnessPrime_19⟩

private theorem row_20 : hasPrefixPrime 20 := by
  unfold hasPrefixPrime
  rw [show pr 20 = 71 from prime_at (by norm_num) counted_71]
  have hd : (Nat.digits 10 71).length = 2 := by decide
  rw [hd]
  exact ⟨12758924377980929, by decide, witnessPrime_20⟩

private theorem row_21 : hasPrefixPrime 21 := by
  unfold hasPrefixPrime
  rw [show pr 21 = 73 from prime_at (by norm_num) counted_73]
  have hd : (Nat.digits 10 73).length = 2 := by decide
  rw [hd]
  exact ⟨1816925049196118017, by decide, witnessPrime_21⟩

private theorem row_22 : hasPrefixPrime 22 := by
  unfold hasPrefixPrime
  rw [show pr 22 = 79 from prime_at (by norm_num) counted_79]
  have hd : (Nat.digits 10 79).length = 2 := by decide
  rw [hd]
  exact ⟨6735678593756561409, by decide, witnessPrime_22⟩

private theorem row_23 : hasPrefixPrime 23 := by
  unfold hasPrefixPrime
  rw [show pr 23 = 83 from prime_at (by norm_num) counted_83]
  have hd : (Nat.digits 10 83).length = 2 := by decide
  rw [hd]
  exact ⟨803558326862492991489, by decide, witnessPrime_23⟩

private theorem row_24 : hasPrefixPrime 24 := by
  unfold hasPrefixPrime
  rw [show pr 24 = 89 from prime_at (by norm_num) counted_89]
  have hd : (Nat.digits 10 89).length = 2 := by decide
  rw [hd]
  exact ⟨6806909887463561363457, by decide, witnessPrime_24⟩

private theorem row_25 : hasPrefixPrime 25 := by
  unfold hasPrefixPrime
  rw [show pr 25 = 97 from prime_at (by norm_num) counted_97]
  have hd : (Nat.digits 10 97).length = 2 := by decide
  rw [hd]
  exact ⟨16269038504295027179521, by decide, witnessPrime_25⟩

private theorem row_26 : hasPrefixPrime 26 := by
  unfold hasPrefixPrime
  rw [show pr 26 = 101 from prime_at (by norm_num) counted_101]
  have hd : (Nat.digits 10 101).length = 3 := by decide
  rw [hd]
  exact ⟨44823796824715330322433, by decide, witnessPrime_26⟩

private theorem row_27 : hasPrefixPrime 27 := by
  unfold hasPrefixPrime
  rw [show pr 27 = 103 from prime_at (by norm_num) counted_103]
  have hd : (Nat.digits 10 103).length = 3 := by decide
  rw [hd]
  exact ⟨136483985873051467120641, by decide, witnessPrime_27⟩

private theorem row_28 : hasPrefixPrime 28 := by
  unfold hasPrefixPrime
  rw [show pr 28 = 107 from prime_at (by norm_num) counted_107]
  have hd : (Nat.digits 10 107).length = 3 := by decide
  rw [hd]
  exact ⟨8361831096249223837908993, by decide, witnessPrime_28⟩

private theorem row_29 : hasPrefixPrime 29 := by
  unfold hasPrefixPrime
  rw [show pr 29 = 109 from prime_at (by norm_num) counted_109]
  have hd : (Nat.digits 10 109).length = 3 := by decide
  rw [hd]
  exact ⟨20226928578945335120887809, by decide, witnessPrime_29⟩

private theorem row_30 : hasPrefixPrime 30 := by
  unfold hasPrefixPrime
  rw [show pr 30 = 113 from prime_at (by norm_num) counted_113]
  have hd : (Nat.digits 10 113).length = 3 := by decide
  rw [hd]
  exact ⟨348884847067631420451061761, by decide, witnessPrime_30⟩

private theorem row_31 : hasPrefixPrime 31 := by
  unfold hasPrefixPrime
  rw [show pr 31 = 127 from prime_at (by norm_num) counted_127]
  have hd : (Nat.digits 10 127).length = 3 := by decide
  rw [hd]
  exact ⟨8482575571976478902070542337, by decide, witnessPrime_31⟩

private theorem row_32 : hasPrefixPrime 32 := by
  unfold hasPrefixPrime
  rw [show pr 32 = 131 from prime_at (by norm_num) counted_131]
  have hd : (Nat.digits 10 131).length = 3 := by decide
  rw [hd]
  exact ⟨24640296503601674480515022849, by decide, witnessPrime_32⟩

private theorem row_33 : hasPrefixPrime 33 := by
  unfold hasPrefixPrime
  rw [show pr 33 = 137 from prime_at (by norm_num) counted_137]
  have hd : (Nat.digits 10 137).length = 3 := by decide
  rw [hd]
  exact ⟨262791555962964880814893957121, by decide, witnessPrime_33⟩

private theorem row_34 : hasPrefixPrime 34 := by
  unfold hasPrefixPrime
  rw [show pr 34 = 139 from prime_at (by norm_num) counted_139]
  have hd : (Nat.digits 10 139).length = 3 := by decide
  rw [hd]
  exact ⟨7426330426594386474928196026369, by decide, witnessPrime_34⟩

private theorem row_35 : hasPrefixPrime 35 := by
  unfold hasPrefixPrime
  rw [show pr 35 = 149 from prime_at (by norm_num) counted_149]
  have hd : (Nat.digits 10 149).length = 3 := by decide
  rw [hd]
  exact ⟨96306600699953819705998919598081, by decide, witnessPrime_35⟩

private theorem row_36 : hasPrefixPrime 36 := by
  unfold hasPrefixPrime
  rw [show pr 36 = 151 from prime_at (by norm_num) counted_151]
  have hd : (Nat.digits 10 151).length = 3 := by decide
  rw [hd]
  exact ⟨408187691259719714766230850109441, by decide, witnessPrime_36⟩

private theorem row_37 : hasPrefixPrime 37 := by
  unfold hasPrefixPrime
  rw [show pr 37 = 157 from prime_at (by norm_num) counted_157]
  have hd : (Nat.digits 10 157).length = 3 := by decide
  rw [hd]
  exact ⟨4564022350686478351873011835994113, by decide, witnessPrime_37⟩

private theorem row_38 : hasPrefixPrime 38 := by
  unfold hasPrefixPrime
  rw [show pr 38 = 163 from prime_at (by norm_num) counted_163]
  have hd : (Nat.digits 10 163).length = 3 := by decide
  rw [hd]
  exact ⟨92081182394450823270776911347843073, by decide, witnessPrime_38⟩

private theorem row_39 : hasPrefixPrime 39 := by
  unfold hasPrefixPrime
  rw [show pr 39 = 167 from prime_at (by norm_num) counted_167]
  have hd : (Nat.digits 10 167).length = 3 := by decide
  rw [hd]
  exact ⟨565804218635957227936177536590938113, by decide, witnessPrime_39⟩

private theorem row_40 : hasPrefixPrime 40 := by
  unfold hasPrefixPrime
  rw [show pr 40 = 173 from prime_at (by norm_num) counted_173]
  have hd : (Nat.digits 10 173).length = 3 := by decide
  rw [hd]
  exact ⟨1153311010379809973095720132613767169, by decide, witnessPrime_40⟩

private theorem row_41 : hasPrefixPrime 41 := by
  unfold hasPrefixPrime
  rw [show pr 41 = 179 from prime_at (by norm_num) counted_179]
  have hd : (Nat.digits 10 179).length = 3 := by decide
  rw [hd]
  exact ⟨92430150944621255625932367954744180737, by decide, witnessPrime_41⟩

private theorem row_42 : hasPrefixPrime 42 := by
  unfold hasPrefixPrime
  rw [show pr 42 = 181 from prime_at (by norm_num) counted_181]
  have hd : (Nat.digits 10 181).length = 3 := by decide
  rw [hd]
  exact ⟨24902289956122899023675925459567116289, by decide, witnessPrime_42⟩

private theorem row_43 : hasPrefixPrime 43 := by
  unfold hasPrefixPrime
  rw [show pr 43 = 191 from prime_at (by norm_num) counted_191]
  have hd : (Nat.digits 10 191).length = 3 := by decide
  rw [hd]
  exact ⟨2386902095674164664165293766537348382721, by decide, witnessPrime_43⟩

private theorem row_44 : hasPrefixPrime 44 := by
  unfold hasPrefixPrime
  rw [show pr 44 = 193 from prime_at (by norm_num) counted_193]
  have hd : (Nat.digits 10 193).length = 3 := by decide
  rw [hd]
  exact ⟨38927476850774755550505689562250993467393, by decide, witnessPrime_44⟩

private theorem row_45 : hasPrefixPrime 45 := by
  unfold hasPrefixPrime
  rw [show pr 45 = 197 from prime_at (by norm_num) counted_197]
  have hd : (Nat.digits 10 197).length = 3 := by decide
  rw [hd]
  exact ⟨570664493232239394543004071744077717045249, by decide, witnessPrime_45⟩

private theorem row_46 : hasPrefixPrime 46 := by
  unfold hasPrefixPrime
  rw [show pr 46 = 199 from prime_at (by norm_num) counted_199]
  have hd : (Nat.digits 10 199).length = 3 := by decide
  rw [hd]
  exact ⟨4522898693582607221100803009987832191123457, by decide, witnessPrime_46⟩

private theorem row_47 : hasPrefixPrime 47 := by
  unfold hasPrefixPrime
  rw [show pr 47 = 211 from prime_at (by norm_num) counted_211]
  have hd : (Nat.digits 10 211).length = 3 := by decide
  rw [hd]
  exact ⟨14972762427502664181873752619886909029613569, by decide, witnessPrime_47⟩

private theorem row_48 : hasPrefixPrime 48 := by
  unfold hasPrefixPrime
  rw [show pr 48 = 223 from prime_at (by norm_num) counted_223]
  have hd : (Nat.digits 10 223).length = 3 := by decide
  rw [hd]
  exact ⟨57628662002925317425638092597073873192615937, by decide, witnessPrime_48⟩

private theorem row_49 : hasPrefixPrime 49 := by
  unfold hasPrefixPrime
  rw [show pr 49 = 227 from prime_at (by norm_num) counted_227]
  have hd : (Nat.digits 10 227).length = 3 := by decide
  rw [hd]
  exact ⟨6816881789182500258230692764307116314576551937, by decide, witnessPrime_49⟩

private theorem row_50 : hasPrefixPrime 50 := by
  unfold hasPrefixPrime
  rw [show pr 50 = 229 from prime_at (by norm_num) counted_229]
  have hd : (Nat.digits 10 229).length = 3 := by decide
  rw [hd]
  exact ⟨81542347951366004800520680075770686034986139649, by decide, witnessPrime_50⟩

private theorem row_51 : hasPrefixPrime 51 := by
  unfold hasPrefixPrime
  rw [show pr 51 = 233 from prime_at (by norm_num) counted_233]
  have hd : (Nat.digits 10 233).length = 3 := by decide
  rw [hd]
  exact ⟨183728034299725367302761688658515382213143429121, by decide, witnessPrime_51⟩

private theorem row_52 : hasPrefixPrime 52 := by
  unfold hasPrefixPrime
  rw [show pr 52 = 239 from prime_at (by norm_num) counted_239]
  have hd : (Nat.digits 10 239).length = 3 := by decide
  rw [hd]
  exact ⟨6497309813348060124492204446525081480815387344897, by decide, witnessPrime_52⟩

private theorem row_53 : hasPrefixPrime 53 := by
  unfold hasPrefixPrime
  rw [show pr 53 = 241 from prime_at (by norm_num) counted_241]
  have hd : (Nat.digits 10 241).length = 3 := by decide
  rw [hd]
  exact ⟨67391074903810655416132393796456013030500530651137, by decide, witnessPrime_53⟩

private theorem row_54 : hasPrefixPrime 54 := by
  unfold hasPrefixPrime
  rw [show pr 54 = 251 from prime_at (by norm_num) counted_251]
  have hd : (Nat.digits 10 251).length = 3 := by decide
  rw [hd]
  exact ⟨39213241054532454010536346010501720260221041901569, by decide, witnessPrime_54⟩

private theorem row_55 : hasPrefixPrime 55 := by
  unfold hasPrefixPrime
  rw [show pr 55 = 257 from prime_at (by norm_num) counted_257]
  have hd : (Nat.digits 10 257).length = 3 := by decide
  rw [hd]
  exact ⟨5984325893956247509086738752411799124760462947778561, by decide, witnessPrime_55⟩

private theorem row_56 : hasPrefixPrime 56 := by
  unfold hasPrefixPrime
  rw [show pr 56 = 263 from prime_at (by norm_num) counted_263]
  have hd : (Nat.digits 10 263).length = 3 := by decide
  rw [hd]
  exact ⟨92895616152717735916629880184841413777611122332925953, by decide, witnessPrime_56⟩

private theorem row_57 : hasPrefixPrime 57 := by
  unfold hasPrefixPrime
  rw [show pr 57 = 269 from prime_at (by norm_num) counted_269]
  have hd : (Nat.digits 10 269).length = 3 := by decide
  rw [hd]
  exact ⟨60721014680627452243224540225767839561908537750716417, by decide, witnessPrime_57⟩

private theorem row_58 : hasPrefixPrime 58 := by
  unfold hasPrefixPrime
  rw [show pr 58 = 271 from prime_at (by norm_num) counted_271]
  have hd : (Nat.digits 10 271).length = 3 := by decide
  rw [hd]
  exact ⟨8934432409999188888649816232239174711571716339119685633, by decide, witnessPrime_58⟩

private theorem row_59 : hasPrefixPrime 59 := by
  unfold hasPrefixPrime
  rw [show pr 59 = 277 from prime_at (by norm_num) counted_277]
  have hd : (Nat.digits 10 277).length = 3 := by decide
  rw [hd]
  exact ⟨57325483933411947015560529259975088294412350550494412801, by decide, witnessPrime_59⟩

private theorem row_60 : hasPrefixPrime 60 := by
  unfold hasPrefixPrime
  rw [show pr 60 = 281 from prime_at (by norm_num) counted_281]
  have hd : (Nat.digits 10 281).length = 3 := by decide
  rw [hd]
  exact ⟨807540018746570385799718128616055157282699700098236940289, by decide, witnessPrime_60⟩

private theorem row_61 : hasPrefixPrime 61 := by
  unfold hasPrefixPrime
  rw [show pr 61 = 283 from prime_at (by norm_num) counted_283]
  have hd : (Nat.digits 10 283).length = 3 := by decide
  rw [hd]
  exact ⟨286324657085106281396490398494215147901110326541311541249, by decide, witnessPrime_61⟩

private theorem row_62 : hasPrefixPrime 62 := by
  unfold hasPrefixPrime
  rw [show pr 62 = 293 from prime_at (by norm_num) counted_293]
  have hd : (Nat.digits 10 293).length = 3 := by decide
  rw [hd]
  exact ⟨35642641471190882238822132522078516503351772487386293862401, by decide, witnessPrime_62⟩

private theorem row_63 : hasPrefixPrime 63 := by
  unfold hasPrefixPrime
  rw [show pr 63 = 307 from prime_at (by norm_num) counted_307]
  have hd : (Nat.digits 10 307).length = 3 := by decide
  rw [hd]
  exact ⟨684695763448931000938890157370184718089156821293579718623233, by decide, witnessPrime_63⟩

private theorem row_64 : hasPrefixPrime 64 := by
  unfold hasPrefixPrime
  rw [show pr 64 = 311 from prime_at (by norm_num) counted_311]
  have hd : (Nat.digits 10 311).length = 3 := by decide
  rw [hd]
  exact ⟨8464142140103003473620185449568675519650184809732346006732801, by decide, witnessPrime_64⟩

private theorem row_65 : hasPrefixPrime 65 := by
  unfold hasPrefixPrime
  rw [show pr 65 = 313 from prime_at (by norm_num) counted_313]
  have hd : (Nat.digits 10 313).length = 3 := by decide
  rw [hd]
  exact ⟨17213810052396732468413727113832669904583595084403868979691521, by decide, witnessPrime_65⟩

private theorem row_66 : hasPrefixPrime 66 := by
  unfold hasPrefixPrime
  rw [show pr 66 = 317 from prime_at (by norm_num) counted_317]
  have hd : (Nat.digits 10 317).length = 3 := by decide
  rw [hd]
  exact ⟨158147919308392703165974241190580534602160476922256317761978369, by decide, witnessPrime_66⟩

private theorem row_67 : hasPrefixPrime 67 := by
  unfold hasPrefixPrime
  rw [show pr 67 = 331 from prime_at (by norm_num) counted_331]
  have hd : (Nat.digits 10 331).length = 3 := by decide
  rw [hd]
  exact ⟨5743105019646462631080245640016184743493479747464474018176827393, by decide, witnessPrime_67⟩

private theorem row_68 : hasPrefixPrime 68 := by
  unfold hasPrefixPrime
  rw [show pr 68 = 337 from prime_at (by norm_num) counted_337]
  have hd : (Nat.digits 10 337).length = 3 := by decide
  rw [hd]
  exact ⟨14331498814860296202624839121915158965029467000009425183813140481, by decide, witnessPrime_68⟩

private theorem row_69 : hasPrefixPrime 69 := by
  unfold hasPrefixPrime
  rw [show pr 69 = 347 from prime_at (by norm_num) counted_347]
  have hd : (Nat.digits 10 347).length = 3 := by decide
  rw [hd]
  exact ⟨319937922901601729733655300745085787716024631010968916717603913729, by decide, witnessPrime_69⟩

private theorem row_70 : hasPrefixPrime 70 := by
  unfold hasPrefixPrime
  rw [show pr 70 = 349 from prime_at (by norm_num) counted_349]
  have hd : (Nat.digits 10 349).length = 3 := by decide
  rw [hd]
  exact ⟨1734342562682082156170125879776853965285783100606332747934771183617, by decide, witnessPrime_70⟩

private theorem row_71 : hasPrefixPrime 71 := by
  unfold hasPrefixPrime
  rw [show pr 71 = 353 from prime_at (by norm_num) counted_353]
  have hd : (Nat.digits 10 353).length = 3 := by decide
  rw [hd]
  exact ⟨10790147300550471065123010223961274796249907422514807125453523910657, by decide, witnessPrime_71⟩

private theorem row_72 : hasPrefixPrime 72 := by
  unfold hasPrefixPrime
  rw [show pr 72 = 359 from prime_at (by norm_num) counted_359]
  have hd : (Nat.digits 10 359).length = 3 := by decide
  rw [hd]
  exact ⟨430008966452329742500645140145716140930409441310912318073331842547713, by decide, witnessPrime_72⟩

private theorem row_73 : hasPrefixPrime 73 := by
  unfold hasPrefixPrime
  rw [show pr 73 = 367 from prime_at (by norm_num) counted_367]
  have hd : (Nat.digits 10 367).length = 3 := by decide
  rw [hd]
  exact ⟨3619905882293968431429765808284340877195951603050707672256005275649, by decide, witnessPrime_73⟩

private theorem row_74 : hasPrefixPrime 74 := by
  unfold hasPrefixPrime
  rw [show pr 74 = 373 from prime_at (by norm_num) counted_373]
  have hd : (Nat.digits 10 373).length = 3 := by decide
  rw [hd]
  exact ⟨91073552031228138901219228368570016835439245354590460912370297960660993, by decide, witnessPrime_74⟩

private theorem row_75 : hasPrefixPrime 75 := by
  unfold hasPrefixPrime
  rw [show pr 75 = 379 from prime_at (by norm_num) counted_379]
  have hd : (Nat.digits 10 379).length = 3 := by decide
  rw [hd]
  exact ⟨216453024407527300602660852811163484926182475901889273404893476652318721, by decide, witnessPrime_75⟩

private theorem row_76 : hasPrefixPrime 76 := by
  unfold hasPrefixPrime
  rw [show pr 76 = 383 from prime_at (by norm_num) counted_383]
  have hd : (Nat.digits 10 383).length = 3 := by decide
  rw [hd]
  exact ⟨4941554101483187360547225362504638603553798168530948602946259905631223809, by decide, witnessPrime_76⟩

private theorem row_77 : hasPrefixPrime 77 := by
  unfold hasPrefixPrime
  rw [show pr 77 = 389 from prime_at (by norm_num) counted_389]
  have hd : (Nat.digits 10 389).length = 3 := by decide
  rw [hd]
  exact ⟨671825225687784435461073856836962973712957510502600963403733859609608193, by decide, witnessPrime_77⟩

private theorem row_78 : hasPrefixPrime 78 := by
  unfold hasPrefixPrime
  rw [show pr 78 = 397 from prime_at (by norm_num) counted_397]
  have hd : (Nat.digits 10 397).length = 3 := by decide
  rw [hd]
  exact ⟨696072116836971977245267847222042890576695379939320045676096636553200140289, by decide, witnessPrime_78⟩

private theorem row_79 : hasPrefixPrime 79 := by
  unfold hasPrefixPrime
  rw [show pr 79 = 401 from prime_at (by norm_num) counted_401]
  have hd : (Nat.digits 10 401).length = 3 := by decide
  rw [hd]
  exact ⟨7329642904426244934771859769194631155393305875207342411923424852665778044929, by decide, witnessPrime_79⟩

private theorem row_80 : hasPrefixPrime 80 := by
  unfold hasPrefixPrime
  rw [show pr 80 = 409 from prime_at (by norm_num) counted_409]
  have hd : (Nat.digits 10 409).length = 3 := by decide
  rw [hd]
  exact ⟨841645990446435046210509357862326327311067871928296218716763670127581331457, by decide, witnessPrime_80⟩

private theorem row_81 : hasPrefixPrime 81 := by
  unfold hasPrefixPrime
  rw [show pr 81 = 419 from prime_at (by norm_num) counted_419]
  have hd : (Nat.digits 10 419).length = 3 := by decide
  rw [hd]
  exact ⟨131178011197966122257099798635011457633197619410829146574123613643056443555841, by decide, witnessPrime_81⟩

private theorem row_82 : hasPrefixPrime 82 := by
  unfold hasPrefixPrime
  rw [show pr 82 = 421 from prime_at (by norm_num) counted_421]
  have hd : (Nat.digits 10 421).length = 3 := by decide
  rw [hd]
  exact ⟨7842642558479734498996699926465731463212461430623185701281955072243660264308737, by decide, witnessPrime_82⟩

private theorem row_83 : hasPrefixPrime 83 := by
  unfold hasPrefixPrime
  rw [show pr 83 = 431 from prime_at (by norm_num) counted_431]
  have hd : (Nat.digits 10 431).length = 3 := by decide
  rw [hd]
  exact ⟨2447297698580584470063459633986819301219091938043558047691071105583377169776641, by decide, witnessPrime_83⟩

private theorem row_84 : hasPrefixPrime 84 := by
  unfold hasPrefixPrime
  rw [show pr 84 = 433 from prime_at (by norm_num) counted_433]
  have hd : (Nat.digits 10 433).length = 3 := by decide
  rw [hd]
  exact ⟨288439905753812097622294495229734167359325659563039888576385393578551282417795073, by decide, witnessPrime_84⟩

private theorem row_85 : hasPrefixPrime 85 := by
  unfold hasPrefixPrime
  rw [show pr 85 = 439 from prime_at (by norm_num) counted_439]
  have hd : (Nat.digits 10 439).length = 3 := by decide
  rw [hd]
  exact ⟨8394931464442131699062465430812612420659283120063204396727376664102445049268142081, by decide, witnessPrime_85⟩

private theorem row_86 : hasPrefixPrime 86 := by
  unfold hasPrefixPrime
  rw [show pr 86 = 443 from prime_at (by norm_num) counted_443]
  have hd : (Nat.digits 10 443).length = 3 := by decide
  rw [hd]
  exact ⟨55076855700728201266620489779171911425265524452169928581420058296466980564233093121, by decide, witnessPrime_86⟩

private theorem row_87 : hasPrefixPrime 87 := by
  unfold hasPrefixPrime
  rw [show pr 87 = 449 from prime_at (by norm_num) counted_449]
  have hd : (Nat.digits 10 449).length = 3 := by decide
  rw [hd]
  exact ⟨435689361386394881799184228813746114647915024540973499606312003872952122738577768449, by decide, witnessPrime_87⟩

private theorem row_88 : hasPrefixPrime 88 := by
  unfold hasPrefixPrime
  rw [show pr 88 = 457 from prime_at (by norm_num) counted_457]
  have hd : (Nat.digits 10 457).length = 3 := by decide
  rw [hd]
  exact ⟨796361392730233706162700832798812500420416221082396705319004426620079293292282380289, by decide, witnessPrime_88⟩

private theorem row_89 : hasPrefixPrime 89 := by
  unfold hasPrefixPrime
  rw [show pr 89 = 461 from prime_at (by norm_num) counted_461]
  have hd : (Nat.digits 10 461).length = 3 := by decide
  rw [hd]
  exact ⟨80396405155446825495853650793632629113304475382816146877615174659580578791264465453057, by decide, witnessPrime_89⟩

private theorem row_90 : hasPrefixPrime 90 := by
  unfold hasPrefixPrime
  rw [show pr 90 = 463 from prime_at (by norm_num) counted_463]
  have hd : (Nat.digits 10 463).length = 3 := by decide
  rw [hd]
  exact ⟨753917952126043809893946396910433393675360618526746513232658452871230964187372684574721, by decide, witnessPrime_90⟩

private theorem row_91 : hasPrefixPrime 91 := by
  unfold hasPrefixPrime
  rw [show pr 91 = 467 from prime_at (by norm_num) counted_467]
  have hd : (Nat.digits 10 467).length = 3 := by decide
  rw [hd]
  exact ⟨1590279864193017254015792271906973332381713260173366660828352446615823952950621401776129, by decide, witnessPrime_91⟩

private theorem row_92 : hasPrefixPrime 92 := by
  unfold hasPrefixPrime
  rw [show pr 92 = 479 from prime_at (by norm_num) counted_479]
  have hd : (Nat.digits 10 479).length = 3 := by decide
  rw [hd]
  exact ⟨30024232229597424367119547398005285521561989245183616042156237055139684079916600373805057, by decide, witnessPrime_92⟩

private theorem row_93 : hasPrefixPrime 93 := by
  unfold hasPrefixPrime
  rw [show pr 93 = 487 from prime_at (by norm_num) counted_487]
  have hd : (Nat.digits 10 487).length = 3 := by decide
  rw [hd]
  exact ⟨989473908847766455410034113601306573450789759183095479541348974828679572602149141051604993, by decide, witnessPrime_93⟩

private theorem row_94 : hasPrefixPrime 94 := by
  unfold hasPrefixPrime
  rw [show pr 94 = 491 from prime_at (by norm_num) counted_491]
  have hd : (Nat.digits 10 491).length = 3 := by decide
  rw [hd]
  exact ⟨1214167224620388130477693595307254960674224144444724648944149157110408209882793268085784577, by decide, witnessPrime_94⟩

private theorem row_95 : hasPrefixPrime 95 := by
  unfold hasPrefixPrime
  rw [show pr 95 = 499 from prime_at (by norm_num) counted_499]
  have hd : (Nat.digits 10 499).length = 3 := by decide
  rw [hd]
  exact ⟨6108272709700059773001587474509084410318477069396930428793421401495355889397216051871088641, by decide, witnessPrime_95⟩

private theorem row_96 : hasPrefixPrime 96 := by
  unfold hasPrefixPrime
  rw [show pr 96 = 503 from prime_at (by norm_num) counted_503]
  have hd : (Nat.digits 10 503).length = 3 := by decide
  rw [hd]
  exact ⟨538997062074284636869626609291006386634575167070113667248829956808222251098727074886364168193, by decide, witnessPrime_96⟩

private theorem row_97 : hasPrefixPrime 97 := by
  unfold hasPrefixPrime
  rw [show pr 97 = 509 from prime_at (by norm_num) counted_509]
  have hd : (Nat.digits 10 509).length = 3 := by decide
  rw [hd]
  exact ⟨3828458709826583211565436001998304550590276948189515830737896779160713238597874175852945604609, by decide, witnessPrime_97⟩

private theorem row_98 : hasPrefixPrime 98 := by
  unfold hasPrefixPrime
  rw [show pr 98 = 521 from prime_at (by norm_num) counted_521]
  have hd : (Nat.digits 10 521).length = 3 := by decide
  rw [hd]
  exact ⟨9009903417221675615855466062620862225402684689582040272981606844557152985963613536251595980801, by decide, witnessPrime_98⟩

private theorem row_99 : hasPrefixPrime 99 := by
  unfold hasPrefixPrime
  rw [show pr 99 = 523 from prime_at (by norm_num) counted_523]
  have hd : (Nat.digits 10 523).length = 3 := by decide
  rw [hd]
  exact ⟨83200218569120646518362512427973315127937170247169740312236240588277533749677195466949821202433, by decide, witnessPrime_99⟩

private theorem row_100 : hasPrefixPrime 100 := by
  unfold hasPrefixPrime
  rw [show pr 100 = 541 from prime_at (by norm_num) counted_541]
  have hd : (Nat.digits 10 541).length = 3 := by decide
  rw [hd]
  exact ⟨4660386464634530431305180711496812014274629657791126416689630779082560487493149291020672819003393, by decide, witnessPrime_100⟩

theorem finite_range_proof (n : ℕ) (hl : 1 ≤ n) (hh : n ≤ 100) : hasPrefixPrime n := by
  interval_cases n
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39
  · exact row_40
  · exact row_41
  · exact row_42
  · exact row_43
  · exact row_44
  · exact row_45
  · exact row_46
  · exact row_47
  · exact row_48
  · exact row_49
  · exact row_50
  · exact row_51
  · exact row_52
  · exact row_53
  · exact row_54
  · exact row_55
  · exact row_56
  · exact row_57
  · exact row_58
  · exact row_59
  · exact row_60
  · exact row_61
  · exact row_62
  · exact row_63
  · exact row_64
  · exact row_65
  · exact row_66
  · exact row_67
  · exact row_68
  · exact row_69
  · exact row_70
  · exact row_71
  · exact row_72
  · exact row_73
  · exact row_74
  · exact row_75
  · exact row_76
  · exact row_77
  · exact row_78
  · exact row_79
  · exact row_80
  · exact row_81
  · exact row_82
  · exact row_83
  · exact row_84
  · exact row_85
  · exact row_86
  · exact row_87
  · exact row_88
  · exact row_89
  · exact row_90
  · exact row_91
  · exact row_92
  · exact row_93
  · exact row_94
  · exact row_95
  · exact row_96
  · exact row_97
  · exact row_98
  · exact row_99
  · exact row_100

end OMA.S_oeis_a088104

theorem OMA.solution : OMA.R_oeis_a088104_R1.H1 := OMA.S_oeis_a088104.finite_range_proof
