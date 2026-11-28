import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3 of step
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.
Credit: @DPS0340

Proves sharp structural constraints on the 607-and-223, non-3967 family and splits it into
four strictly narrower subcases H1, H2, H3, H4:
  (1) Abundancy boosts the all-prime exclusion from q < 152 to q < 2100, and the simple-prime
      exclusion to q < 2223 unconditionally (and q < 3051 when 8191 is simple).
  (2) The 2-adic valuation satisfies a = 0 or 64 <= a: a = 16 contradicts 2^23 | prod (p+1),
      and a = 48 contradicts 193 | 2^48 + 1 (in fact a = 16 mod 32 forces 3 nmid a, 7 nmid a,
      80 <= a, and 65537^2 | n; a = 64 mod 128 forces 3 nmid a, 274177^2 | n or 137089^2 | n,
      and 67280421310721^2 | n).
  (3) Sharpening the N-leaf fiber bound via p = 1 mod 3 (ratio-4 telescoping, coefficient 4/3)
      and combining with parent lower bounds for 31 (>= 37633), 223 (>= 936599), 607 / 19423
      (>= 155383), and 8191 / 16381 (>= 2096767):
        * when 8191 is simple (H1): Y4 > 2901/2900, forcing 2 <= S.card <= 19 and some z < 220436;
        * when 8191 is not simple (H2, H3, H4): Y4 > 1151/1150, forcing 2 <= S.card <= 5 and some
          z < 23010, split by the three Fermat classes a = 16 mod 32, a = 64 mod 128, and 128 | a.
  (4) A singleton kernel S = {z} is refuted unconditionally (z < 11600, z = 257 mod 384 leaves
      only six primes, each eliminated by modular order checks).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3

namespace Erdos1052H3H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7

-- Section 1. Fast modular exponentiation via List.foldl, Lucas primality, and divisibility witnesses.

theorem zmod_pow_foldl {m a : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (a : ZMod m) ^ e = (acc : ZMod m) →
    (a : ZMod m) ^ (bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x b => if b then (x * x % m) * a % m else x * x % m) acc : ℕ) : ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * a % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

theorem zmod_pow_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = 1) :
    (a : ZMod p) ^ e = 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he, hr, Nat.cast_one] at h
  exact h

theorem zmod_pow_ne_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 % p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he] at h
  rw [h]
  exact zmod_ne_one hr

theorem dvd_two_pow_add_one_bits {p a : ℕ} (hp : 1 < p) (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = a)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * 2 % p else x * x % p) 1 = p - 1) :
    p ∣ 2 ^ a + 1 := by
  have h := zmod_pow_foldl (m := p) (a := 2) bits 1 0 (by simp)
  rw [he, hr] at h
  simp only [Nat.cast_ofNat] at h
  have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [h]
    have h1 : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
      have : p - 1 + 1 = p := by omega
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) this
    rw [h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp h0

theorem dvd_193_48 : 193 ∣ 2 ^ 48 + 1 :=
  dvd_two_pow_add_one_bits (p := 193) (a := 48) (by decide)
    [true, true, false, false, false, false] (by decide) (by decide)

theorem dvd_449_112 : 449 ∣ 2 ^ 112 + 1 :=
  dvd_two_pow_add_one_bits (p := 449) (a := 112) (by decide)
    [true, true, true, false, false, false, false] (by decide) (by decide)

theorem dvd_769_192 : 769 ∣ 2 ^ 192 + 1 :=
  dvd_two_pow_add_one_bits (p := 769) (a := 192) (by decide)
    [true, true, false, false, false, false, false, false] (by decide) (by decide)

theorem prime_65537 : Nat.Prime 65537 := by
  refine lucas_primality 65537 (3 : ZMod 65537) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 65537) (a := 3) (e := 65536)
      [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
      (by decide) (by decide)
  · have e : 65537 - 1 = 2 ^ 16 := by norm_num
    rw [e] at hd
    have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
    rw [hq2]
    exact zmod_pow_ne_one_bits (p := 65537) (a := 3) (e := 32768)
      [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
      (by decide) (by decide)

theorem prime_137089 : Nat.Prime 137089 := by
  refine lucas_primality 137089 (11 : ZMod 137089) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 137089) (a := 11) (e := 137088)
      [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false]
      (by decide) (by decide)
  · have e : 137089 - 1 = 2 ^ 7 * (3 ^ 2 * (7 * 17)) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 68544)
        [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)]
        exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 45696)
          [true, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 19584)
            [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false]
            (by decide) (by decide)
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 137089) (a := 11) (e := 8064)
            [true, true, true, true, true, true, false, false, false, false, false, false, false]
            (by decide) (by decide)

theorem prime_274177 : Nat.Prime 274177 := by
  refine lucas_primality 274177 (5 : ZMod 274177) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 274177) (a := 5) (e := 274176)
      [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false]
      (by decide) (by decide)
  · have e : 274177 - 1 = 2 ^ 8 * (3 ^ 2 * (7 * 17)) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 137088)
        [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)]
        exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 91392)
          [true, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 39168)
            [true, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false]
            (by decide) (by decide)
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 274177) (a := 5) (e := 16128)
            [true, true, true, true, true, true, false, false, false, false, false, false, false, false]
            (by decide) (by decide)

theorem prime_166571 : Nat.Prime 166571 := by
  refine lucas_primality 166571 (2 : ZMod 166571) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 166571) (a := 2) (e := 166570)
      [true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false]
      (by decide) (by decide)
  · have e : 166571 - 1 = 2 * (5 * 16657) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1]
      exact zmod_pow_ne_one_bits (p := 166571) (a := 2) (e := 83285)
        [true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 166571) (a := 2) (e := 33314)
          [true, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false]
          (by decide) (by decide)
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 166571) (a := 2) (e := 10)
          [true, false, true, false] (by decide) (by decide)

theorem prime_2998279 : Nat.Prime 2998279 := by
  refine lucas_primality 2998279 (3 : ZMod 2998279) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 2998279) (a := 3) (e := 2998278)
      [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false]
      (by decide) (by decide)
  · have e : 2998279 - 1 = 2 * (3 ^ 2 * 166571) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1]
      exact zmod_pow_ne_one_bits (p := 2998279) (a := 3) (e := 1499139)
        [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)]
        exact zmod_pow_ne_one_bits (p := 2998279) (a := 3) (e := 999426)
          [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false]
          (by decide) (by decide)
      · rw [(Nat.prime_dvd_prime_iff_eq hq prime_166571).mp h2]
        exact zmod_pow_ne_one_bits (p := 2998279) (a := 3) (e := 18)
          [true, false, false, true, false] (by decide) (by decide)

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 67280421310721) (a := 3) (e := 67280421310720)
      [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false]
      (by decide) (by decide)
  · have e : 67280421310721 - 1 = 2 ^ 8 * (5 * (47 * (373 * 2998279))) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 67280421310721) (a := 3) (e := 33640210655360)
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 67280421310721) (a := 3) (e := 13456084262144)
          [true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
          exact zmod_pow_ne_one_bits (p := 67280421310721) (a := 3) (e := 1431498325760)
            [true, false, true, false, false, true, true, false, true, false, true, false, false, true, false, true, true, true, true, true, true, false, false, true, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false]
            (by decide) (by decide)
        · rcases hq.dvd_mul.mp h3 with h4 | h4
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
            exact zmod_pow_ne_one_bits (p := 67280421310721) (a := 3) (e := 180376464640)
              [true, false, true, false, false, true, true, true, true, true, true, true, true, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, false, true, false, false, false, false, false, false, false, false]
              (by decide) (by decide)
          · rw [(Nat.prime_dvd_prime_iff_eq hq prime_2998279).mp h4]
            exact zmod_pow_ne_one_bits (p := 67280421310721) (a := 3) (e := 22439680)
              [true, false, true, false, true, false, true, true, false, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false, false]
              (by decide) (by decide)

-- Section 2. Mod-3 sharpened N-leaf bound and parameterized masterT_mod3.

theorem tail_bound_4 : ∀ (n : ℕ) (Q : Finset ℕ) (x : ℕ), Q.card = n → 4 ≤ x →
    (∀ q ∈ Q, x ≤ q + 1) → (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1) →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * (x : ℚ)) / (3 * (x : ℚ) - 8)
  | 0, Q, x, hcard, hx, _, _ => by
    rw [Finset.card_eq_zero.mp hcard, Finset.prod_empty]
    have hxq : (4 : ℚ) ≤ x := by exact_mod_cast hx
    rw [le_div_iff₀ (by linarith)]
    linarith
  | n + 1, Q, x, hcard, hx, hge, hstep => by
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let q := Q.min' hne
    have hqQ : q ∈ Q := Finset.min'_mem Q hne
    have hqge : x ≤ q + 1 := hge q hqQ
    have hcard' : (Q.erase q).card = n := by rw [Finset.card_erase_of_mem hqQ, hcard]; omega
    have ih := tail_bound_4 n (Q.erase q) (4 * (q + 1)) hcard' (by omega)
      (fun q' hq' => by
        obtain ⟨hne', hq'Q⟩ := Finset.mem_erase.mp hq'
        have hle : q ≤ q' := Finset.min'_le Q q' hq'Q
        exact hstep q hqQ q' hq'Q (lt_of_le_of_ne hle (Ne.symm hne')))
      (fun q1 h1 q2 h2 hlt => hstep q1 (Finset.mem_of_mem_erase h1) q2
        (Finset.mem_of_mem_erase h2) hlt)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    have hxq : (4 : ℚ) ≤ x := by exact_mod_cast hx
    have hqq : (x : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hqge
    have hq1_pos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    have hprod_le : (((q : ℚ) + 1) / ((q : ℚ) - 1)) * ∏ q' ∈ Q.erase q, (((q' : ℚ) + 1) / ((q' : ℚ) - 1)) ≤
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) * ((3 * ((4 * (q + 1) : ℕ) : ℚ)) / (3 * ((4 * (q + 1) : ℕ) : ℚ) - 8)) :=
      mul_le_mul_of_nonneg_left ih (div_nonneg (by linarith) hq1_pos.le)
    refine hprod_le.trans ?_
    push_cast
    have hstep1 : (((q : ℚ) + 1) / ((q : ℚ) - 1)) *
        ((3 * (4 * ((q : ℚ) + 1))) / (3 * (4 * ((q : ℚ) + 1)) - 8)) ≤
        (3 * ((q : ℚ) + 1)) / (3 * ((q : ℚ) + 1) - 8) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hq1_pos (by linarith)) (by linarith)]
      nlinarith
    have hstep2 : (3 * ((q : ℚ) + 1)) / (3 * ((q : ℚ) + 1) - 8) ≤
        (3 * (x : ℚ)) / (3 * (x : ℚ) - 8) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact hstep1.trans hstep2

theorem fiber_bound_mod3 {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q % 3 = 1 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * (u : ℚ)) / (3 * (u : ℚ) - 4) := by
  have htb := tail_bound_4 Q.card Q (2 * u) rfl (by omega)
    (fun q hq => by
      obtain ⟨_, k, hk, he⟩ := hQ q hq
      have h2k : 2 ≤ 2 ^ k := by
        have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        norm_num at this; exact this
      have := Nat.mul_le_mul_right u h2k
      omega)
    (fun q hq q' hq' hlt => by
      obtain ⟨hq3, k, _, he⟩ := hQ q hq
      obtain ⟨hq'3, k', _, he'⟩ := hQ q' hq'
      have hkk : k < k' := by
        by_contra hcon
        have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := Nat.mul_le_mul_right u this
        omega
      have hne1 : k' ≠ k + 1 := by
        intro h1
        rw [h1, pow_succ', mul_assoc, ← he] at he'
        omega
      have h2k : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul := Nat.mul_le_mul_right u h2k
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm (2 ^ k) 4, mul_assoc, ← he] at hmul
      omega)
  refine htb.trans (le_of_eq ?_)
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  push_cast
  rw [div_eq_div_iff (by linarith) (by linarith)]
  ring

theorem nleaf_bound_mod3 {N : Finset ℕ} {T : ℚ}
    (hTd : (1050 / 787 : ℚ) * (525 / 2099) * (T - 1) < 1)
    (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z)
    (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ T) (L : Finset ℕ)
    (hL : ∀ q ∈ L, q % 3 = 1 ∧ 2 ∣ q + 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1 / (1 - (1050 / 787 : ℚ) * (525 / 2099) * (T - 1)) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨_, h2, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have h3 : ∀ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2), 3 ≤ u ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, _, _⟩ := hu q hq
    obtain ⟨_, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    refine ⟨by omega, h0, hne1, fun r hr hrd => ?_⟩
    exact hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
  refine (Finset.prod_le_prod (g := fun u : ℕ => (3 * (u : ℚ)) / (3 * (u : ℚ) - 4))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨_, h2, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_bound_mod3 (h3 u hu').1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, _, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).1, _, hk, by rw [← hqu]; exact he⟩)
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  rw [← hU] at h3
  have hUge : ∀ u : ℕ, u ∈ U → (2100 : ℚ) ≤ (u : ℚ) := fun u hu' => by
    obtain ⟨_, h0, h1, hr⟩ := h3 u hu'
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have := (hN _ hmem).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    exact_mod_cast (by omega : 2100 ≤ u)
  have hstep : ∏ u ∈ U, ((3 * (u : ℚ)) / (3 * (u : ℚ) - 4)) ≤
      ∏ u ∈ U, (1 + 1050 / 787 * (1 / (u : ℚ))) := by
    refine Finset.prod_le_prod (fun u hu' => ?_) (fun u hu' => ?_)
    · have := hUge u hu'
      exact div_nonneg (by linarith) (by linarith)
    · have h := hUge u hu'
      have hw : (u : ℚ) * (1 / (u : ℚ)) = 1 := by field_simp
      have hw2 : 1 / (u : ℚ) ≤ 1 / 2100 := one_div_le_one_div_of_le (by norm_num) h
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  have hσ : ∑ u ∈ U, 1 / (u : ℚ) ≤ (525 / 2099 : ℚ) * (T - 1) := by
    have h1U : 1 ∉ U := fun h => (h3 1 h).2.2.1 rfl
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le; omega)⟩
      · obtain ⟨_, h0, _, hr⟩ := h3 u hu'
        exact ⟨h0, hr⟩)
    rw [Finset.sum_insert h1U] at hs
    have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ ∏ z ∈ N, (1 + 525 / 2099 * (4 / (z : ℚ))) := by
      refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
      · have : (2100 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        exact div_nonneg (by linarith) (by linarith)
      · have h : (2100 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        have hw : (z : ℚ) * (1 / (z : ℚ)) = 1 := by field_simp
        have hw2 : 1 / (z : ℚ) ≤ 1 / 2100 := one_div_le_one_div_of_le (by norm_num) h
        have e : (525 : ℚ) / 2099 * (4 / (z : ℚ)) = 2100 / 2099 * (1 / (z : ℚ)) := by ring
        rw [e, div_le_iff₀ (by linarith)]
        nlinarith
    have hL2 := prod_one_add_mul_le N (fun z => 4 / (z : ℚ)) (525 / 2099) (by norm_num) (by norm_num)
      (fun z hz => by
        have : (2100 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        positivity)
    simp only [Nat.cast_one, div_one] at hs
    have hfin := hs.trans (hprod.trans hL2)
    linarith
  have hL1 := one_sub_sum_mul_prod_le U (fun u => 1050 / 787 * (1 / (u : ℚ))) (fun u _ => by positivity)
  rw [← Finset.mul_sum] at hL1
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + 1050 / 787 * (1 / (u : ℚ))) := Finset.prod_nonneg fun u hu' => by
    have := hUge u hu'
    positivity
  refine hstep.trans ?_
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - (1050 / 787 : ℚ) * (525 / 2099) * (T - 1) ≤
      1 - 1050 / 787 * ∑ u ∈ U, 1 / (u : ℚ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

theorem kk_bound_T {N Z : Finset ℕ} {T : ℚ} (hZ : Z ⊆ N) (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ T) :
    ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ 1 + (1 / 8400 : ℚ) * (T - 1) := by
  have h1 : ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ N, (1 + 1 / 8400 * (4 / (z : ℚ))) := by
    calc ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ Z, (1 + 1 / 8400 * (4 / (z : ℚ))) :=
          Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => by
            have hq : (2100 : ℚ) ≤ z := by exact_mod_cast hNb z (hZ hz)
            have hw : 1 / (z : ℚ) ≤ 1 / 2100 := one_div_le_one_div_of_le (by norm_num) hq
            have e1 : 1 / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) := by ring
            have e2 : (1 : ℚ) / 8400 * (4 / (z : ℚ)) = 1 / 2100 * (1 / (z : ℚ)) := by ring
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℚ) ≤ 1 / (z : ℚ))
            linarith)
      _ ≤ ∏ z ∈ N, (1 + 1 / 8400 * (4 / (z : ℚ))) :=
          Finset.prod_le_prod_of_subset_of_one_le hZ (fun z _ => by positivity)
            (fun z _ _ => by
              have : (0 : ℚ) ≤ 1 / 8400 * (4 / (z : ℚ)) := by positivity
              linarith)
  have h2 := prod_one_add_mul_le N (fun z => 4 / (z : ℚ)) (1 / 8400) (by norm_num) (by norm_num)
    (fun z _ => by positivity)
  have h3 := h1.trans h2
  linarith

theorem mersenne_bound_8191 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤
      β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1
        · exact h1.2.2.2.1
        · exact h1.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q =
        β 3 * β 7 * β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 32768 / 32767 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 131071), q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨hL', hge⟩ := Finset.mem_filter.mp hq
      exact ⟨hL', by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 * β 8191 := by
    obtain ⟨a, b, c, d, e⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  rw [← hsplit]
  exact mul_le_mul hsmall htail hnnB hM

theorem masterT_mod3 {m K K' : ℕ} {N P : Finset ℕ} {T : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + (1 / 8400 : ℚ) * (T - 1))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ T)
    (hTd : (1050 / 787 : ℚ) * (525 / 2099) * (T - 1) < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 48 ≤ m) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191)
    (hfin : 281474976710657 / 281474976710656 *
      (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) *
      ((1 + (1 / 8400 : ℚ) * (T - 1)) *
        (1 / (1 - (1050 / 787 : ℚ) * (525 / 2099) * (T - 1)))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - (1050 / 787 : ℚ) * (525 / 2099) * (T - 1)) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_bound_mod3 hTd (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) hY _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqPin : q ∈ P := hLP q hqL
    have hqP := hP q hqPin
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hqgt5 : 5 < q := by
      set u := (q + 1) / 2 ^ (q + 1).factorization 2
      have hN0 : q + 1 ≠ 0 := by omega
      have hu0 : u ≠ 0 := (Nat.ordCompl_pos 2 hN0).ne'
      have hodd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hN0
      have hdvd : u ∣ q + 1 := Nat.ordCompl_dvd (q + 1) 2
      have rN : u.minFac ∈ N := hleaf q hqL u.minFac (Nat.minFac_prime hne)
        (fun h2' => hodd (h2' ▸ Nat.minFac_dvd u)) ((Nat.minFac_dvd u).trans hdvd)
      have hge := hNb _ rN
      have hle1 := Nat.minFac_le (Nat.pos_of_ne_zero hu0)
      have hle2 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hq3 : q % 3 = 1 := by
      have hn3 : ¬ 3 ∣ q := fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp hd
        omega
      have hn3' : ¬ 3 ∣ q + 1 := fun hd => by
        have := T3 q hqPin hd
        omega
      omega
    exact ⟨hq3, h2, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
    refine mersenne_bound_8191 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - (1050 / 787 : ℚ) * (525 / 2099) * (T - 1)) :=
    div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - (1050 / 787 : ℚ) * (525 / 2099) * (T - 1))) *
        ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have hPp : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by
    exact_mod_cast (hP p hp).1.pos
  have heq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hcast : (((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) : ℕ) : ℚ) =
        ((2 ^ (m + 1) * K * ∏ p ∈ P, p : ℕ) : ℚ) := by exact_mod_cast E
    push_cast at hcast
    have h1' : 1 + 1 / (2 : ℚ) ^ m = ((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m := by field_simp
    have h2' : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
      field_simp
    rw [h1', h2']
    have hden : (2 : ℚ) ^ m * (K : ℚ) * ∏ p ∈ P, (p : ℚ) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff hden]
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 281474976710657 / 281474976710656 := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hinv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    have h48 : (2 : ℚ) ^ 48 = 281474976710656 := by norm_num
    rw [h48] at hinv
    linarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hP_le : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (1 / (1 - (1050 / 787 : ℚ) * (525 / 2099) * (T - 1))) *
        ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) :=
    hpath.trans hprodL
  have hstep1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
      281474976710657 / 281474976710656 * (1 + (1 / 8400 : ℚ) * (T - 1)) :=
    mul_le_mul hT hKr (div_nonneg (Nat.cast_nonneg _) hKq.le) (by norm_num)
  have hstep2 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (281474976710657 / 281474976710656 * (1 + (1 / 8400 : ℚ) * (T - 1))) *
        ((1 / (1 - (1050 / 787 : ℚ) * (525 / 2099) * (T - 1))) *
          ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767))) :=
    mul_le_mul hstep1 hP_le hP0 (by
      have hKnn : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
      have : (0 : ℚ) ≤ 1 + (1 / 8400 : ℚ) * (T - 1) := hKnn.trans hKr
      positivity)
  linarith

-- Section 3. Arithmetic parent lower bounds for 31, 223, 607, 19423, 8191, 16381.

theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcop : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m, m % 2 = 1 ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd h2 hd
  have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
  refine ⟨k.factorization 2, k / 2 ^ k.factorization 2, ?_, ?_⟩
  · have hnd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    omega
  · rw [Nat.ordProj_mul_ordCompl_eq_self k 2]; exact hk

theorem odd_prime_factor {m : ℕ} (hmo : m % 2 = 1) (hm1 : m ≠ 1) :
    ∃ r k, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hr := Nat.minFac_prime hm1
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hr2 : m.minFac ≠ 2 := fun h => by rw [h] at hk; omega
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  exact ⟨m.minFac, k, hr, hr2, hk, hk1⟩

theorem T31_no3967 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 31 ∣ p + 1) (hsq : ¬ 31 * 31 ∣ p + 1)
    (h3967 : p ≠ 3967) (hge2223 : 2223 ≤ p)
    (hfac : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r ∨ r = 31 ∨ r = 223 ∨ r = 607) :
    37633 ≤ p := by
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by decide) hd
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    by_cases he : e < 10
    · interval_cases e <;> norm_num at hj
      · omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 13 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 59 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have h2e : 1024 ≤ 2 ^ e := by
        have : 2 ^ 10 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; exact this
      have := Nat.mul_le_mul_left (2 * 31) h2e
      omega
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 31 * 2 ^ e * k, by rw [hj]; ring⟩
    rcases hfac r hr hr2 hrp with h2100 | rfl | rfl | rfl
    · have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have h1 : 2100 ≤ 2 ^ e * (r * k) :=
        le_trans h2100 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ h2e))
      have := Nat.mul_le_mul_left (2 * 31) h1
      omega
    · exact absurd ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩ hsq
    · by_cases hk1 : k = 1
      · subst hk1
        rw [mul_one] at hj
        by_cases he : e < 2
        · interval_cases e <;> norm_num at hj
          · have : 5 ∣ p := by omega
            have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
          · have : 3 ∣ p := by omega
            have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
        · have h2e : 4 ≤ 2 ^ e := by
            have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
            norm_num at this; exact this
          have := Nat.mul_le_mul_left (2 * 31) (Nat.mul_le_mul_right 223 h2e)
          omega
      · have hk3 : 3 ≤ k := by omega
        have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
        have h1 : 223 * 3 ≤ 2 ^ e * (223 * k) :=
          le_trans (Nat.mul_le_mul_left 223 hk3) (Nat.le_mul_of_pos_left _ h2e)
        have := Nat.mul_le_mul_left (2 * 31) h1
        omega
    · have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have h1 : 607 ≤ 2 ^ e * (607 * k) :=
        le_trans (Nat.le_mul_of_pos_right 607 hk) (Nat.le_mul_of_pos_left _ h2e)
      have := Nat.mul_le_mul_left (2 * 31) h1
      omega

theorem T223_m1 {p e : ℕ} (hp : p.Prime) (hge2223 : 2223 ≤ p)
    (hj : p + 1 = 2 * 223 * 2 ^ e) : 936599 ≤ p := by
  by_cases he : e < 12
  · interval_cases e <;> norm_num at hj
    · have : 5 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · omega
    · have : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have : 5 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have : 17 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have : 5 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have : 13 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
  · have h2e : 4096 ≤ 2 ^ e := by
      have : 2 ^ 12 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this; exact this
    have := Nat.mul_le_mul_left (2 * 223) h2e
    omega

theorem T223_no1783 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 223 ∣ p + 1)
    (hsq : ¬ 223 * 223 ∣ p + 1) (hge2223 : 2223 ≤ p)
    (hfac : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r ∨ r = 223 ∨ r = 607) :
    936599 ≤ p := by
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by decide) hd
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj; exact T223_m1 hp hge2223 hj
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 223 * 2 ^ e * k, by rw [hj]; ring⟩
    rcases hfac r hr hr2 hrp with h2100 | rfl | rfl
    · have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have h1 : 2100 ≤ 2 ^ e * (r * k) :=
        le_trans h2100 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ h2e))
      have := Nat.mul_le_mul_left (2 * 223) h1
      omega
    · exact absurd ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩ hsq
    · by_cases hk1 : k = 1
      · subst hk1
        rw [mul_one] at hj
        by_cases he : e < 2
        · interval_cases e <;> norm_num at hj
          · have : 11 ∣ p := by omega
            have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
          · have : 3 ∣ p := by omega
            have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
        · have h2e : 4 ≤ 2 ^ e := by
            have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
            norm_num at this; exact this
          have := Nat.mul_le_mul_left (2 * 223) (Nat.mul_le_mul_right 607 h2e)
          omega
      · have hko : k % 2 = 1 := by omega
        obtain ⟨r', k', hr', hr'2, rfl, hk'⟩ := odd_prime_factor hko hk1
        have hr'p : r' ∣ p + 1 := ⟨2 * 223 * 2 ^ e * 607 * k', by rw [hj]; ring⟩
        have hr'ge : 223 ≤ r' := by
          rcases hfac r' hr' hr'2 hr'p with h | rfl | rfl
          · exact le_trans (by decide) h
          · exact le_refl _
          · decide
        have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
        have h1 : 607 * 223 ≤ 2 ^ e * (607 * (r' * k')) :=
          le_trans (Nat.mul_le_mul_left 607 (le_trans hr'ge (Nat.le_mul_of_pos_right r' hk')))
            (Nat.le_mul_of_pos_left _ h2e)
        have h2 := Nat.mul_le_mul_left (2 * 223) h1
        rw [← hj] at h2
        exact Nat.le_of_lt_succ (lt_of_lt_of_le (by decide) h2)

theorem T607_no19423 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 607 ∣ p + 1)
    (hsq : ¬ 607 * 607 ∣ p + 1) (h19423 : p ≠ 19423) (hge2223 : 2223 ≤ p)
    (hfac : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r ∨ r = 607) :
    155383 ≤ p := by
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by decide) hd
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    by_cases he : e < 8
    · interval_cases e <;> norm_num at hj
      · omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 5 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 5 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have h2e : 256 ≤ 2 ^ e := by
        have : 2 ^ 8 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; exact this
      have := Nat.mul_le_mul_left (2 * 607) h2e
      omega
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 607 * 2 ^ e * k, by rw [hj]; ring⟩
    rcases hfac r hr hr2 hrp with h2100 | rfl
    · have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have h1 : 2100 ≤ 2 ^ e * (r * k) :=
        le_trans h2100 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ h2e))
      have := Nat.mul_le_mul_left (2 * 607) h1
      omega
    · exact absurd ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩ hsq

theorem T19423_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 19423 ∣ p + 1)
    (hfac : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    155383 ≤ p := by
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by decide) hd
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    by_cases he : e < 2
    · interval_cases e <;> norm_num at hj
      · have : 5 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have h2e : 4 ≤ 2 ^ e := by
        have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; exact this
      have := Nat.mul_le_mul_left (2 * 19423) h2e
      omega
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 19423 * 2 ^ e * k, by rw [hj]; ring⟩
    have h2100 := hfac r hr hr2 hrp
    have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have h1 : 2100 ≤ 2 ^ e * (r * k) :=
      le_trans h2100 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ h2e))
    have := Nat.mul_le_mul_left (2 * 19423) h1
    omega

theorem T8191_no16381 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 8191 ∣ p + 1)
    (h16381 : p ≠ 16381) (hfac : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    262111 ≤ p := by
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by decide) hd
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    by_cases he : e < 4
    · interval_cases e <;> norm_num at hj
      · omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 7 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have h2e : 16 ≤ 2 ^ e := by
        have : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; exact this
      have := Nat.mul_le_mul_left (2 * 8191) h2e
      omega
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 8191 * 2 ^ e * k, by rw [hj]; ring⟩
    have h2100 := hfac r hr hr2 hrp
    have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have h1 : 2100 ≤ 2 ^ e * (r * k) :=
      le_trans h2100 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ h2e))
    have := Nat.mul_le_mul_left (2 * 8191) h1
    omega

theorem T16381_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 16381 ∣ p + 1)
    (hfac : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    2096767 ≤ p := by
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by decide) hd
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    by_cases he : e < 6
    · interval_cases e <;> norm_num at hj
      · have : 181 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 7 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 19 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
      · have : 3 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
    · have h2e : 64 ≤ 2 ^ e := by
        have : 2 ^ 6 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; exact this
      have := Nat.mul_le_mul_left (2 * 16381) h2e
      omega
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 16381 * 2 ^ e * k, by rw [hj]; ring⟩
    have h2100 := hfac r hr hr2 hrp
    have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have h1 : 2100 ≤ 2 ^ e * (r * k) :=
      le_trans h2100 (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ h2e))
    have := Nat.mul_le_mul_left (2 * 16381) h1
    omega

-- Section 4. Abundancy boosts and core thin-kernel refutations.

theorem abundancy_2223 {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK0 : 0 < K) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P)
    {q : ℕ} (hq : q ∈ P) (hqt : q < 2223) :
    q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨e3, e5, e7, e19, e31, e223, e607⟩ := hne
  have hsub : ({q, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hA := S_abund hP hK0 hKK E hsub
  have hq1 : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨e3, e5, e7, e19, e31, e223, e607⟩
  rw [Finset.prod_insert hq1, Finset.prod_insert hq1, prod7_succ, prod7_self] at hA
  omega

theorem abundancy_3051 {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK0 : 0 < K) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (m8191 : 8191 ∈ P)
    {q : ℕ} (hq : q ∈ P) (hqt : q < 3051) :
    q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨e3, e5, e7, e19, e31, e223, e607⟩ := hne
  have e8191 : q ≠ 8191 := by omega
  have hsub : ({q, 8191, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hA := S_abund hP hK0 hKK E hsub
  have hq1 : q ∉ ({8191, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨e8191, e3, e5, e7, e19, e31, e223, e607⟩
  have h81 : (8191 : ℕ) ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by decide
  rw [Finset.prod_insert hq1, Finset.prod_insert h81, Finset.prod_insert hq1,
    Finset.prod_insert h81, prod7_succ, prod7_self] at hA
  omega

theorem node_H3H2_core {m K K' : ℕ} {N P : Finset ℕ} {T : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + (1 / 8400 : ℚ) * (T - 1))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ T)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (n3967 : 3967 ∉ P)
    (hs : ∀ q ∈ P, q < 2223 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hcase : (8191 ∈ P ∧ T = 2901 / 2900) ∨ (8191 ∉ P ∧ T = 1151 / 1150)) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 m223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 m607 hd (by norm_num)
  have n127 : 127 ∉ P := fun hx => by
    rcases hs 127 hx (by norm_num) with h | h | h | h | h | h | h <;> exact absurd h (by decide)
  have hge2223 : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p ≠ 7 → p ≠ 19 → p ≠ 31 → p ≠ 223 → p ≠ 607 →
      2223 ≤ p := fun p hp e3 e5 e7 e19 e31 e223 e607 => by
    by_contra hlt
    rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  have h31_ge : ∀ p ∈ P, 31 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 31 ≤ c') → 37633 ≤ p := by
    intro p hp hd hmin
    have hsq := S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp
    have hpne : p ≠ 3967 := fun h => n3967 (h ▸ hp)
    have hpbig : 2223 ≤ p := by
      refine hge2223 p hp ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals intro h; subst h; norm_num at hd
    refine T31_no3967 (hP p hp).1 (hP p hp).2 hd hsq hpne hpbig (fun r hr hr2 hrp => ?_)
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · have hle := hmin r hr hr2 hrN hrp
      have hrP := S1 r hr hr2 hrN p hp hrp
      by_cases hlt : r < 2223
      · rcases hs r hrP hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · exact Or.inl (by omega)
  have h223_ge : ∀ p ∈ P, 223 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 223 ≤ c') → 936599 ≤ p := by
    intro p hp hd hmin
    have hsq := S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp
    have hpbig : 2223 ≤ p := by
      refine hge2223 p hp ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals intro h; subst h; norm_num at hd
    refine T223_no1783 (hP p hp).1 (hP p hp).2 hd hsq hpbig (fun r hr hr2 hrp => ?_)
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · have hle := hmin r hr hr2 hrN hrp
      have hrP := S1 r hr hr2 hrN p hp hrp
      by_cases hlt : r < 2223
      · rcases hs r hrP hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · exact Or.inl (by omega)
  have h607_ge : ∀ p ∈ P, 607 ∣ p + 1 → p ≠ 19423 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 607 ≤ c') → 155383 ≤ p := by
    intro p hp hd hne19 hmin
    have hsq := S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp
    have hpbig : 2223 ≤ p := by
      refine hge2223 p hp ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals intro h; subst h; norm_num at hd
    refine T607_no19423 (hP p hp).1 (hP p hp).2 hd hsq hne19 hpbig (fun r hr hr2 hrp => ?_)
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · have hle := hmin r hr hr2 hrN hrp
      have hrP := S1 r hr hr2 hrN p hp hrp
      by_cases hlt : r < 2223
      · rcases hs r hrP hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · exact Or.inl (by omega)
  have h19423_ge : ∀ p ∈ P, 19423 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 19423 ≤ c') → 155383 ≤ p := by
    intro p hp hd hmin
    refine T19423_ge (hP p hp).1 (hP p hp).2 hd (fun r hr hr2 hrp => ?_)
    by_cases hrN : r ∈ N
    · exact hNb r hrN
    · have := hmin r hr hr2 hrN hrp; omega
  have h8191_ge : ∀ p ∈ P, 8191 ∣ p + 1 → p ≠ 16381 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 8191 ≤ c') → 262111 ≤ p := by
    intro p hp hd hne16 hmin
    refine T8191_no16381 (hP p hp).1 (hP p hp).2 hd hne16 (fun r hr hr2 hrp => ?_)
    by_cases hrN : r ∈ N
    · exact hNb r hrN
    · have := hmin r hr hr2 hrN hrp; omega
  have h16381_ge : ∀ p ∈ P, 16381 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 16381 ≤ c') → 2096767 ≤ p := by
    intro p hp hd hmin
    refine T16381_ge (hP p hp).1 (hP p hp).2 hd (fun r hr hr2 hrp => ?_)
    by_cases hrN : r ∈ N
    · exact hNb r hrN
    · have := hmin r hr hr2 hrN hrp; omega
  -- Define β uniformly covering 19423 (if present) and 8191/16381 (if present).
  set b607val : ℚ := 608 / 607 * (19424 / 19423 * (155384 / 155382))
  set b8191val : ℚ := if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (2096768 / 2096766)) else 1
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * b607val)) else
      if p = 5 then 6 / 5 * (20 / 19 * b607val) else
      if p = 19 then 20 / 19 * b607val else
      if p = 607 then b607val else
      if p = 19423 then 19424 / 19423 * (155384 / 155382) else
      if p = 7 then 8 / 7 * (224 / 223 * (936600 / 936598)) else
      if p = 223 then 224 / 223 * (936600 / 936598) else
      if p = 31 then 32 / 31 * (37634 / 37632) else
      if p = 127 then 1 else
      if p = 8191 then b8191val else
      if p = 16381 then 16382 / 16381 * (2096768 / 2096766) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * b607val)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * b607val) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * b607val := by rw [hβ]; norm_num
  have b607 : β 607 = b607val := by rw [hβ]; norm_num
  have b19423 : β 19423 = 19424 / 19423 * (155384 / 155382) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (936600 / 936598)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (936600 / 936598) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (37634 / 37632) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = b8191val := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (2096768 / 2096766) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 19423 → c ≠ 7 → c ≠ 223 →
      c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 16381 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e19423 e7 e223 e31 e127 e8191 e16381 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e19423, if_neg e7,
        if_neg e223, if_neg e31, if_neg e127, if_neg e8191, if_neg e16381]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; simp only [b607val]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; simp only [b607val]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; simp only [b607val]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; simp only [b607val]; norm_num
    by_cases e19423 : p = 19423; · subst e19423; rw [b19423]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp n127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; simp only [b8191val, if_pos hp]; norm_num
    by_cases e16381 : p = 16381; · subst e16381; rw [b16381]; norm_num
    rw [bd p e3 e5 e19 e607 e19423 e7 e223 e31 e127 e8191 e16381]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hTd : (1050 / 787 : ℚ) * (525 / 2099) * (T - 1) < 1 := by
    rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  refine masterT_mod3 hP hN hK hKr hNb hY hTd E hm T3 β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      by_cases hp19 : p = 19423
      · subst hp19; rw [b607, b19423]; simp only [b607val]; norm_num
      · have hge := h607_ge p hp hd hp19 hmin
        rw [b607]; simp only [b607val]
        exact step_ge (t := 155383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e19423 : c = 19423
    · subst e19423
      have hge := h19423_ge p hp hd hmin
      rw [b19423]
      exact step_ge (t := 155383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge := h223_ge p hp hd hmin
      rw [b223]
      exact step_ge (t := 936599) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge := h31_ge p hp hd hmin
      rw [b31]
      exact step_ge (t := 37633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127; exact absurd hc n127
    by_cases e8191 : c = 8191
    · subst e8191
      by_cases hp16 : p = 16381
      · subst hp16; rw [b8191, b16381]; simp only [b8191val, if_pos hc]; norm_num
      · have hge := h8191_ge p hp hd hp16 hmin
        rw [b8191]; simp only [b8191val, if_pos hc]
        exact step_ge (t := 262111) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge := h16381_ge p hp hd hmin
      rw [b16381]
      exact step_ge (t := 2096767) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e19423 e7 e223 e31 e127 e8191 e16381) hne
  · rw [b3, b7, b31, b127, b8191]; simp only [b607val, b8191val]
    split_ifs <;> norm_num
  · rcases hcase with ⟨h8, rfl⟩ | ⟨h8, rfl⟩
    · rw [b3, b7, b31, b127, b8191]; simp only [b607val, b8191val, if_pos h8]; norm_num
    · rw [b3, b7, b31, b127, b8191]; simp only [b607val, b8191val, if_neg h8]; norm_num

-- Section 5. 2-adic valuation, Fermat factors, singleton refutation, and cardinality bounds.

theorem odd_mult {c m : ℕ} (hm : Odd m) : 2 ^ c + 1 ∣ 2 ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

theorem neg_one_of_dvd {z a : ℕ} (hd : z ∣ 2 ^ a + 1) : (2 : ZMod z) ^ a = -1 := by
  have h0 : ((2 ^ a + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

theorem neg_one_ne_one {z : ℕ} (hz : 2 < z) : (-1 : ZMod z) ≠ 1 := by
  intro h
  have e5 : (2 : ZMod z) = 0 := by linear_combination -h
  have h2 : ((2 : ℕ) : ZMod z) = 0 := by exact_mod_cast e5
  have h3 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 z).mp h2)
  omega

theorem no_div_bits {z a c t : ℕ} (hz : 2 < z) (ht : Odd t) (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = c * t)
    (h1 : bits.foldl (fun x b => if b then (x * x % z) * 2 % z else x * x % z) 1 = 1)
    (hc : c ∣ a) (hd : z ∣ 2 ^ a + 1) : False := by
  obtain ⟨k, rfl⟩ := hc
  have e1 := neg_one_of_dvd hd
  have e2 : ((2 : ZMod z) ^ c) ^ t = 1 := by
    rw [← pow_mul]
    exact zmod_pow_one_bits bits he h1
  have e3 : ((2 : ZMod z) ^ (c * k)) ^ t = -1 := by rw [e1, ht.neg_one_pow]
  have e4 : ((2 : ZMod z) ^ (c * k)) ^ t = 1 := by
    rw [← pow_mul, mul_right_comm, pow_mul, pow_mul, e2, one_pow]
  exact neg_one_ne_one hz (e3.symm.trans e4)

theorem mod128 {z a : ℕ} (hzp : z.Prime) (hz : 2 < z) (h64 : 64 ∣ a) (hd : z ∣ 2 ^ a + 1) :
    z % 128 = 1 := by
  have hf : Fact z.Prime := ⟨hzp⟩
  obtain ⟨m, rfl⟩ := h64
  have e1 := neg_one_of_dvd hd
  have hx64 : ((2 : ZMod z) ^ m) ^ 64 = -1 := by rw [← pow_mul, mul_comm]; exact e1
  have hord : orderOf ((2 : ZMod z) ^ m) = 2 ^ (6 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 6)
      (by rw [show (2 : ℕ) ^ 6 = 64 by norm_num, hx64]; exact neg_one_ne_one hz)
      (by rw [show (2 : ℕ) ^ (6 + 1) = 64 * 2 by norm_num, pow_mul, hx64]; norm_num)
  have hx0 : (2 : ZMod z) ^ m ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hx64
    exact one_ne_zero (neg_eq_zero.mp hx64.symm)
  obtain ⟨k, hk⟩ := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have := hzp.two_le
  omega

theorem z_list_11600 {z : ℕ} (hzp : z.Prime) (h384 : z % 384 = 257)
    (hlo : 2100 ≤ z) (hhi : z < 11600) :
    z = 3329 ∨ z = 4481 ∨ z = 7937 ∨ z = 9473 ∨ z = 9857 ∨ z = 11393 := by
  have hj : z = 384 * (z / 384) + 257 := by omega
  generalize z / 384 = j at hj
  subst hj
  have h5 : 5 ≤ j := by omega
  have h29 : j ≤ 29 := by omega
  interval_cases j <;> first | (norm_num at hzp; done) | norm_num

theorem card_and_min_of_Y4 {S : Finset ℕ} {T : ℚ} {Kmin M : ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hY4 : T < ∏ z ∈ S, (1 + 4 / (z : ℚ)))
    (hK : 1 ≤ Kmin) (hKbound : 1 + (4 : ℚ) / ((Kmin : ℚ) + 3) * (4 / 2097) ≤ T)
    (hMpos : 0 < M) (hMbound : (1 + 4 / (M : ℚ)) ^ (Kmin - 1) ≤ T) :
    S.card ≤ Kmin - 1 ∧ ∃ z ∈ S, z < M := by
  have hcard : S.card ≤ Kmin - 1 := by
    by_contra hlt
    have hge : Kmin ≤ S.card := by omega
    have hge_q : (Kmin : ℚ) ≤ S.card := by exact_mod_cast hge
    have hprod : ∏ z ∈ S, (1 + ((Kmin : ℚ) + 3) / (z : ℚ)) ≤ 2101 / 2097 := by
      refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans hadm2
      have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
      have hz0 : (0 : ℚ) < z := by linarith
      have hden : (0 : ℚ) < (z : ℚ) - 2 - S.card := by linarith
      rw [show 1 + ((Kmin : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + ((Kmin : ℚ) + 3)) / (z : ℚ) by
        field_simp]
      rw [div_le_div_iff₀ hz0 hden]
      nlinarith [mul_nonneg (sub_nonneg.mpr hge_q) hz0.le]
    have hc0 : (0 : ℚ) ≤ 4 / ((Kmin : ℚ) + 3) := by positivity
    have hc1 : 4 / ((Kmin : ℚ) + 3) ≤ 1 := by
      have hKq : (1 : ℚ) ≤ Kmin := by exact_mod_cast hK
      rw [div_le_one (by linarith)]; linarith
    have hstep := prod_one_add_mul_le S (fun z => ((Kmin : ℚ) + 3) / (z : ℚ))
      (4 / ((Kmin : ℚ) + 3)) hc0 hc1 (fun _ _ => by positivity)
    have heq : ∀ z : ℕ, 4 / ((Kmin : ℚ) + 3) * (((Kmin : ℚ) + 3) / (z : ℚ)) = 4 / (z : ℚ) := by
      intro z
      have hne : ((Kmin : ℚ) + 3) ≠ 0 := by positivity
      field_simp
    simp only [heq] at hstep
    have h1 : ∏ z ∈ S, (1 + 4 / (z : ℚ)) ≤ 1 + 4 / ((Kmin : ℚ) + 3) * (4 / 2097) := by
      have : ∏ z ∈ S, (1 + ((Kmin : ℚ) + 3) / (z : ℚ)) - 1 ≤ 4 / 2097 := by linarith
      nlinarith
    linarith
  refine ⟨hcard, ?_⟩
  by_contra hnone
  push Not at hnone
  have hM0 : (0 : ℚ) < M := by exact_mod_cast hMpos
  have hle1 : ∏ z ∈ S, (1 + 4 / (z : ℚ)) ≤ (1 + 4 / (M : ℚ)) ^ S.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by positivity) (fun z hz => ?_)
    have hzq : (M : ℚ) ≤ z := by exact_mod_cast hnone z hz
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 4) hM0 hzq
    linarith
  have hle2 : (1 + 4 / (M : ℚ)) ^ S.card ≤ (1 + 4 / (M : ℚ)) ^ (Kmin - 1) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hcard
  linarith

theorem v2_ge_48 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (h16 : 16 ∣ m) (h64 : m % 64 ≠ 32) (hm0 : m ≠ 0)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) : 48 ≤ m := by
  have hsub : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hdvd1 : 2 ^ 23 ∣ ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) := by
    rw [prod7_succ]; decide
  have hdvd2 : 2 ^ 23 ∣ ∏ p ∈ P, (p + 1) := hdvd1.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hdvd3 : 2 ^ 23 ∣ 2 ^ (m + 1) * (K * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E]
    exact hdvd2.trans (dvd_mul_left _ _)
  have hcopK : Nat.Coprime 2 K := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2K => by
    have := (hN 2 (hK 2 Nat.prime_two h2K)).2; omega
  have hcopP : Nat.Coprime 2 (∏ p ∈ P, p) := Nat.Coprime.prod_right fun p hp =>
    (Nat.coprime_primes Nat.prime_two (hP p hp).1).mpr (Ne.symm (hP p hp).2)
  have hcop : Nat.Coprime (2 ^ 23) (K * ∏ p ∈ P, p) := (hcopK.mul_right hcopP).pow_left 23
  have h2pow : 2 ^ 23 ∣ 2 ^ (m + 1) := hcop.dvd_of_dvd_mul_right hdvd3
  have hle : 23 ≤ m + 1 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2pow
  obtain ⟨k, rfl⟩ := h16
  omega

theorem fermat_factors_H3H2 {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (m5 : 5 ∈ P) (m19 : 19 ∈ P)
    (hs : ∀ q ∈ P, q < 2223 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    (m % 32 = 16 → 65537 ∈ N ∧ ¬ 3 ∣ m ∧ ¬ 7 ∣ m) ∧
    (m % 128 = 64 → (274177 ∈ N ∨ 137089 ∈ N) ∧ 67280421310721 ∈ N ∧ ¬ 3 ∣ m) := by
  obtain ⟨S1, S5, S2, -, -, -, -, -⟩ := facts hP hK E
  have notP : ∀ q, q < 2223 → q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 →
      q ∉ P := fun q hlt e3 e5 e7 e19 e31 e223 e607 hx => by
    rcases hs q hx hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  constructor
  · intro hm
    refine ⟨?_, ?_, ?_⟩
    · by_contra hN
      have hd : 65537 ∣ 2 ^ m + 1 := by
        have e : m = 16 * (2 * (m / 32) + 1) := by omega
        have h := odd_mult (c := 16) (m := 2 * (m / 32) + 1) ⟨m / 32, rfl⟩
        rw [← e] at h
        have e2 : (2 : ℕ) ^ 16 + 1 = 65537 := by norm_num
        rwa [e2] at h
      have hp := S5 65537 prime_65537 (by decide) hN hd
      have h11P := S1 11 (by norm_num) (by decide) (big_notMem hNb (by decide)) 65537 hp (by decide)
      exact notP 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h11P
    · intro h3
      have e : m = 48 * (2 * (m / 96) + 1) := by obtain ⟨k, hk⟩ := h3; omega
      have hd : 193 ∣ 2 ^ m + 1 := by
        have h := odd_mult (c := 48) (m := 2 * (m / 96) + 1) ⟨m / 96, rfl⟩
        rw [← e] at h
        exact dvd_193_48.trans h
      have hp := S5 193 (by norm_num) (by decide) (big_notMem hNb (by decide)) hd
      exact notP 193 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hp
    · intro h7
      have e : m = 112 * (2 * (m / 224) + 1) := by obtain ⟨k, hk⟩ := h7; omega
      have hd : 449 ∣ 2 ^ m + 1 := by
        have h := odd_mult (c := 112) (m := 2 * (m / 224) + 1) ⟨m / 224, rfl⟩
        rw [← e] at h
        exact dvd_449_112.trans h
      have hp := S5 449 (by norm_num) (by decide) (big_notMem hNb (by decide)) hd
      exact notP 449 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hp
  · intro hm
    have h64pow : 2 ^ 64 + 1 ∣ 2 ^ m + 1 := by
      have e : m = 64 * (2 * (m / 128) + 1) := by omega
      have h := odd_mult (c := 64) (m := 2 * (m / 128) + 1) ⟨m / 128, rfl⟩
      rwa [← e] at h
    refine ⟨?_, ?_, ?_⟩
    · by_contra hN
      rw [not_or] at hN
      have hd : 274177 ∣ 2 ^ m + 1 := dvd_trans ⟨67280421310721, by decide⟩ h64pow
      have hp := S5 274177 prime_274177 (by decide) hN.1 hd
      have hp2 := S1 137089 prime_137089 (by decide) hN.2 274177 hp (⟨2, by decide⟩ : 137089 ∣ 274177 + 1)
      have h5 := S2 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) 137089 hp2 19 m19
        (⟨27418, by decide⟩ : 5 ∣ 137089 + 1) (by decide)
      exact absurd h5 (by decide)
    · by_contra hN
      have hd : 67280421310721 ∣ 2 ^ m + 1 :=
        dvd_trans ⟨274177, by decide⟩ h64pow
      have hp := S5 67280421310721 prime_67280421310721 (by decide) hN hd
      have h3 := S2 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) 67280421310721 hp
        5 m5 (⟨22426807103574, by decide⟩ : 3 ∣ 67280421310721 + 1) (by decide)
      exact absurd h3 (by decide)
    · intro h3
      have e : m = 192 * (2 * (m / 384) + 1) := by obtain ⟨k, hk⟩ := h3; omega
      have hd : 769 ∣ 2 ^ m + 1 := by
        have h := odd_mult (c := 192) (m := 2 * (m / 384) + 1) ⟨m / 384, rfl⟩
        rw [← e] at h
        exact dvd_769_192.trans h
      have hp := S5 769 (by norm_num) (by decide) (big_notMem hNb (by decide)) hd
      exact notP 769 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hp

theorem two_le_card_of_Y4 {a : ℕ} {S : Finset ℕ}
    (hSprime : ∀ z ∈ S, z.Prime) (hNb : ∀ z ∈ S, 2100 ≤ z)
    (hres : ∃ z ∈ S, z ∣ 2 ^ a + 1 ∧ z % 3 = 2)
    (h16 : 16 ∣ a) (h64 : a % 64 ≠ 32)
    (hF4 : a % 32 = 16 → 65537 ∈ S)
    (hF6 : a % 128 = 64 → 274177 ∈ S ∨ 137089 ∈ S)
    (hY4 : 2901 / 2900 < ∏ z ∈ S, (1 + 4 / (z : ℚ))) : 2 ≤ S.card := by
  by_contra hc
  obtain ⟨z, hzS, hzd, hz3⟩ := hres
  have hc1 : S.card = 1 := by
    have := Finset.card_pos.mpr ⟨z, hzS⟩
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
  have hzw : z = w := by rw [hw] at hzS; exact Finset.mem_singleton.mp hzS
  subst hzw
  have hzlo := hNb z hzS
  have hzlt : z < 11600 := by
    rw [hw, Finset.prod_singleton] at hY4
    by_contra hge
    have hz' : (11600 : ℚ) ≤ z := by exact_mod_cast (by omega : 11600 ≤ z)
    have h4z : (4 : ℚ) / z ≤ 4 / 11600 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz'
    linarith
  have notS : ∀ q, q ≠ z → q ∉ S := fun q hq hx =>
    hq (by rw [hw] at hx; exact Finset.mem_singleton.mp hx)
  have hzp := hSprime z hzS
  have h64d : 64 ∣ a := by
    have h32 : ¬ a % 32 = 16 := fun h32 => notS 65537 (by omega) (hF4 h32)
    omega
  have hno64 : ¬ a % 128 = 64 := fun h6 => by
    rcases hF6 h6 with hx | hx
    · exact notS 274177 (by omega) hx
    · exact notS 137089 (by omega) hx
  have hz128 := mod128 hzp (by omega) h64d hzd
  have hlist := z_list_11600 hzp (by omega) hzlo hzlt
  rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hno64 (by
      have h128 : ¬ 128 ∣ a := fun h128 =>
        no_div_bits (c := 128) (t := 13) (by decide) (by decide)
          [true, true, false, true, false, false, false, false, false, false, false]
          (by decide) (by decide) h128 hzd
      omega)
  · exact no_div_bits (c := 64) (t := 35) (by decide) (by decide)
      [true, false, false, false, true, true, false, false, false, false, false, false]
      (by decide) (by decide) h64d hzd
  · exact hno64 (by
      have h128 : ¬ 128 ∣ a := fun h128 =>
        no_div_bits (c := 128) (t := 31) (by decide) (by decide)
          [true, true, true, true, true, false, false, false, false, false, false, false]
          (by decide) (by decide) h128 hzd
      omega)
  · exact no_div_bits (c := 64) (t := 37) (by decide) (by decide)
      [true, false, false, true, false, true, false, false, false, false, false, false]
      (by decide) (by decide) h64d hzd
  · exact no_div_bits (c := 64) (t := 77) (by decide) (by decide)
      [true, false, false, true, true, false, true, false, false, false, false, false, false]
      (by decide) (by decide) h64d hzd
  · exact no_div_bits (c := 64) (t := 89) (by decide) (by decide)
      [true, false, true, true, false, false, true, false, false, false, false, false, false]
      (by decide) (by decide) h64d hzd

theorem a_ge_80 {a : ℕ} (h48 : 48 ≤ a) (h32 : a % 32 = 16) (hn3 : ¬ 3 ∣ a) : 80 ≤ a := by
  have : a ≠ 48 := fun h => hn3 ⟨16, h⟩
  omega

theorem a_dvd_128 {a : ℕ} (h16 : 16 ∣ a) (h64 : a % 64 ≠ 32) (h32 : a % 32 ≠ 16)
    (h6 : a % 128 ≠ 64) (h48 : 48 ≤ a) : 128 ∣ a ∧ 128 ≤ a := by
  obtain ⟨k, rfl⟩ := h16
  omega

theorem a_ge_64_of_mod {a : ℕ} (h6 : a % 128 = 64) : 64 ≤ a := by omega

end Erdos1052H3H2

-- H1: 8191 is a simple prime factor of n, with a >= 64, prime exclusion boosted to 2100
-- (simple primes to 3051), Y4 > 2901/2900, 2 <= S.card <= 19, some z in S below 220436,
-- and the three Fermat classes with odd-divisor exclusions and forced kernel primes.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 3051 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n → ¬ 3967 ∣ n →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n → 64 ≤ padicValNat 2 n →
    2901 / 2900 < ∏ z ∈ S, (1 + 4 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 19 → (∃ z ∈ S, z < 220436) →
    ((padicValNat 2 n % 32 = 16 ∧ 80 ≤ padicValNat 2 n ∧ ¬ 3 ∣ padicValNat 2 n ∧
        ¬ 7 ∣ padicValNat 2 n ∧ 65537 ^ 2 ∣ n) ∨
      (padicValNat 2 n % 128 = 64 ∧ ¬ 3 ∣ padicValNat 2 n ∧
        (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) ∧ 67280421310721 ^ 2 ∣ n) ∨
      (128 ∣ padicValNat 2 n ∧ 128 ≤ padicValNat 2 n)) →
    padicValNat 2 n ≤ A

-- H2: 8191 is not a simple prime of n, a = 16 mod 32, a >= 80, 3 and 7 do not divide a,
-- 65537^2 | n, Y4 > 1151/1150, 2 <= S.card <= 5, and some kernel prime lies below 23010.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 2223 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n → ¬ 3967 ∣ n →
    (8191 ∣ n → 8191 ^ 2 ∣ n) →
    1151 / 1150 < ∏ z ∈ S, (1 + 4 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 5 → (∃ z ∈ S, z < 23010) →
    padicValNat 2 n % 32 = 16 → 80 ≤ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 65537 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 8191 is not a simple prime of n, a = 64 mod 128, a >= 64, 3 does not divide a,
-- (274177^2 | n or 137089^2 | n), 67280421310721^2 | n, Y4 > 1151/1150, 2 <= S.card <= 5,
-- and some kernel prime lies below 23010.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 2223 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n → ¬ 3967 ∣ n →
    (8191 ∣ n → 8191 ^ 2 ∣ n) →
    1151 / 1150 < ∏ z ∈ S, (1 + 4 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 5 → (∃ z ∈ S, z < 23010) →
    padicValNat 2 n % 128 = 64 → 64 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) → 67280421310721 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

-- H4: 8191 is not a simple prime of n, 128 | a, a >= 128, Y4 > 1151/1150, 2 <= S.card <= 5,
-- and some kernel prime lies below 23010.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 2223 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n → ¬ 3967 ∣ n →
    (8191 ∣ n → 8191 ^ 2 ∣ n) →
    1151 / 1150 < ∏ z ∈ S, (1 + 4 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 5 → (∃ z ∈ S, z < 23010) →
    128 ∣ padicValNat 2 n → 128 ≤ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres
    h16 h64 h31 hsmall h607 h223 n433 n991 n1213 n1783 n3967 => ?_⟩
  by_cases ha0 : padicValNat 2 n = 0
  · rw [ha0]; exact Nat.zero_le _
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr ha0)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK, hKr0, E, hmem⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7.setup7 h hS h2
  have hK0 : 0 < K := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.K_pos hNS hK
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn,
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by decide) (by decide)
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m7 := mem 7 (by norm_num) h7 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have m31 := mem 31 (by norm_num) h31 (by decide) (by decide)
  have m223 := mem 223 (by norm_num) h223 (by decide) (by decide)
  have m607 := mem 607 (by norm_num) h607 (by decide) (by decide)
  have n3967P : 3967 ∉ P := fun hx => n3967 ((hmem 3967).mp hx).2.2.1
  have hsP : ∀ q ∈ P, q < 2223 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 :=
    fun q hq hlt => Erdos1052H3H2.abundancy_2223 hP hK0 hKK E m3 m5 m7 m19 m31 m223 m607 hq hlt
  have hall2100 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 := by
    intro q hqp hqn hlt
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    · exact Or.inr (hsP q (mem q hqp hqn hlt hq2) (lt_trans hlt (by decide)))
  have hsimp2223 : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 2223 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 := by
    intro q hqp hqn hnsq hlt
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    · have hqP : q ∈ P := (hmem q).mpr ⟨hqp, hq2, hqn, fun hx => hnsq ((hS q).mp hx).2.2⟩
      exact Or.inr (hsP q hqP hlt)
  have h48 : 48 ≤ padicValNat 2 n :=
    Erdos1052H3H2.v2_ge_48 hP (fun z hz => ⟨(hNS z hz).1, hNb z hz⟩) hK E h16 h64 ha0
      m3 m5 m7 m19 m31 m223 m607
  obtain ⟨hF4, hF6⟩ := Erdos1052H3H2.fermat_factors_H3H2 hP hK E hNb m5 m19 hsP
  have toSq : ∀ q, q ∈ S → q ^ 2 ∣ n := fun q hq => ((hS q).mp hq).2.2
  have hfermat : (padicValNat 2 n % 32 = 16 ∧ 80 ≤ padicValNat 2 n ∧
        ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ 65537 ^ 2 ∣ n) ∨
      (padicValNat 2 n % 128 = 64 ∧ ¬ 3 ∣ padicValNat 2 n ∧
        (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) ∧ 67280421310721 ^ 2 ∣ n) ∨
      (128 ∣ padicValNat 2 n ∧ 128 ≤ padicValNat 2 n) := by
    by_cases h32 : padicValNat 2 n % 32 = 16
    · obtain ⟨h65, hn3, hn7⟩ := hF4 h32
      exact Or.inl ⟨h32, Erdos1052H3H2.a_ge_80 h48 h32 hn3, hn3, hn7, toSq _ h65⟩
    · by_cases h6 : padicValNat 2 n % 128 = 64
      · obtain ⟨h27, h67, hn3⟩ := hF6 h6
        exact Or.inr (Or.inl ⟨h6, hn3, h27.imp (toSq _) (toSq _), toSq _ h67⟩)
      · exact Or.inr (Or.inr (Erdos1052H3H2.a_dvd_128 h16 h64 h32 h6 h48))
  have h64le : 64 ≤ padicValNat 2 n := by
    rcases hfermat with ⟨_, h80, _, _, _⟩ | ⟨h6, _, _, _⟩ | ⟨_, h128le⟩
    · exact le_trans (by decide) h80
    · exact Erdos1052H3H2.a_ge_64_of_mod h6
    · exact le_trans (by decide) h128le
  have hresS := (hres S subset_rfl hNS hadm2).1
  by_cases h8191P : 8191 ∈ P
  · obtain ⟨_, _, h8191n, h8191nS⟩ := (hmem 8191).mp h8191P
    have h8191nsq : ¬ 8191 ^ 2 ∣ n := fun hsq8 =>
      h8191nS ((hS 8191).mpr ⟨by norm_num, by decide, hsq8⟩)
    have hsimp3051 : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 3051 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 := by
      intro q hqp hqn hnsq hlt
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      · have hqP : q ∈ P := (hmem q).mpr ⟨hqp, hq2, hqn, fun hx => hnsq ((hS q).mp hx).2.2⟩
        exact Or.inr (Erdos1052H3H2.abundancy_3051 hP hK0 hKK E m3 m5 m7 m19 m31 m223 m607
          h8191P hqP hlt)
    have hY4 : 2901 / 2900 < ∏ z ∈ S, (1 + 4 / (z : ℚ)) := by
      by_contra hle
      push Not at hle
      have hKr := hKr0.trans (Erdos1052H3H2.kk_bound_T subset_rfl hNb hle)
      exact Erdos1052H3H2.node_H3H2_core hP hNS hK hKr hNb hle E h48 m3 m5 m7 m19 m31 m223 m607
        n3967P hsP (Or.inl ⟨h8191P, rfl⟩)
    have hcard2 : 2 ≤ S.card :=
      Erdos1052H3H2.two_le_card_of_Y4 (fun z hz => (hNS z hz).1) hNb hresS h16 h64
        (fun hm => (hF4 hm).1) (fun hm => (hF6 hm).1) hY4
    obtain ⟨hcard19, hminz⟩ := Erdos1052H3H2.card_and_min_of_Y4 (Kmin := 20) (M := 220436)
      hadm1 hadm2 hY4 (by decide) (by norm_num) (by decide) (by norm_num)
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hall2100 hsimp3051
      h607 h223 n433 n991 n1213 n1783 n3967 h8191n h8191nsq h64le hY4 hcard2 hcard19
      hminz hfermat).trans (le_max_left _ _)
  · have h8191imp : 8191 ∣ n → 8191 ^ 2 ∣ n := fun hd8 => by
      by_contra hnsq8
      exact h8191P ((hmem 8191).mpr ⟨by norm_num, by decide, hd8,
        fun hx => hnsq8 ((hS 8191).mp hx).2.2⟩)
    have hY4 : 1151 / 1150 < ∏ z ∈ S, (1 + 4 / (z : ℚ)) := by
      by_contra hle
      push Not at hle
      have hKr := hKr0.trans (Erdos1052H3H2.kk_bound_T subset_rfl hNb hle)
      exact Erdos1052H3H2.node_H3H2_core hP hNS hK hKr hNb hle E h48 m3 m5 m7 m19 m31 m223 m607
        n3967P hsP (Or.inr ⟨h8191P, rfl⟩)
    have hcard2 : 2 ≤ S.card :=
      Erdos1052H3H2.two_le_card_of_Y4 (fun z hz => (hNS z hz).1) hNb hresS h16 h64
        (fun hm => (hF4 hm).1) (fun hm => (hF6 hm).1) (lt_trans (by norm_num) hY4)
    obtain ⟨hcard5, hminz⟩ := Erdos1052H3H2.card_and_min_of_Y4 (Kmin := 6) (M := 23010)
      hadm1 hadm2 hY4 (by decide) (by norm_num) (by decide) (by norm_num)
    rcases hfermat with ⟨h32, h80, hn3, hn7, h65sq⟩ | ⟨h6, hn3, h27sq, h67sq⟩ | ⟨h128, h128le⟩
    · exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hall2100 hsimp2223
        h607 h223 n433 n991 n1213 n1783 n3967 h8191imp hY4 hcard2 hcard5 hminz
        h32 h80 hn3 hn7 h65sq).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hall2100 hsimp2223
        h607 h223 n433 n991 n1213 n1783 n3967 h8191imp hY4 hcard2 hcard5 hminz
        h6 h64le hn3 h27sq h67sq).trans
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · exact (hA4 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hall2100 hsimp2223
        h607 h223 n433 n991 n1213 n1783 n3967 h8191imp hY4 hcard2 hcard5 hminz
        h128 h128le).trans
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3
