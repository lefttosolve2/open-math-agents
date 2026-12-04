import OMAReductions.R_oeis_a172125_R1

-- Step oeis-a172125.R1.H1: hypothesis H1 of reduction oeis-a172125.R1
-- Credit: @edward

open OMA.S_oeis_a172125

private def smallPrimes97 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isPrime97 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes97.all (fun p => n == p || n % p != 0)

private lemma smallPrimes97_prime : ∀ p ∈ smallPrimes97, Nat.Prime p := by
  intro p hp
  repeat' (rcases List.mem_cons.mp hp with rfl | hp; · norm_num)
  cases hp

private lemma prime_lt_101_mem {p : ℕ} (hp : Nat.Prime p) (h101 : p < 101) :
    p ∈ smallPrimes97 := by
  by_contra hmem
  have h2 : 2 ≤ p := hp.two_le
  have hnot : ∀ q ∈ ([2, 3, 5, 7] : List ℕ), p % q ≠ 0 := by
    intro q hq hmod
    have hqp : Nat.Prime q := by
      repeat' (rcases List.mem_cons.mp hq with rfl | hq; · norm_num)
      cases hq
    have hq_mem : q ∈ smallPrimes97 := by
      repeat' (rcases List.mem_cons.mp hq with rfl | hq; · decide)
      cases hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · exact hqp.ne_one rfl
    · exact hmem hq_mem
  have hmem_dec : (List.range 101).all (fun k =>
      !(decide (k % 2 ≠ 0) && decide (k % 3 ≠ 0) && decide (k % 5 ≠ 0) && decide (k % 7 ≠ 0)) ||
      decide (k < 2) || smallPrimes97.contains k) = true := by decide
  have hk := List.all_eq_true.mp hmem_dec p (List.mem_range.mpr h101)
  have h2357 : (decide (p % 2 ≠ 0) && decide (p % 3 ≠ 0) && decide (p % 5 ≠ 0) && decide (p % 7 ≠ 0)) = true := by
    simp [hnot 2 (by simp), hnot 3 (by simp), hnot 5 (by simp), hnot 7 (by simp)]
  simp only [h2357, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_eq_mem] at hk
  rcases hk with hk | hk
  · omega
  · exact hmem hk

private lemma prime_of_isPrime97 {n : ℕ} (hn : n < 10201) (h : isPrime97 n = true) :
    Nat.Prime n := by
  simp only [isPrime97, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hmf_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt101 : n.minFac < 101 := by nlinarith
  have hmf_mem := prime_lt_101_mem hmf_prime hmf_lt101
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_ne : n ≠ n.minFac := by
    intro heq
    rw [heq] at hnp
    exact hnp hmf_prime
  rcases hall n.minFac hmf_mem with heq | hmod
  · exact hmf_ne heq
  · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)

private def mulBit (a m acc b : ℕ) : ℕ :=
  let s := (acc * acc) % m
  if b % 2 = 0 then s else (s * a) % m

private lemma mulBit_eq (a m acc b : ℕ) :
    mulBit a m acc b = (acc ^ 2 * a ^ (b % 2)) % m := by
  unfold mulBit
  split_ifs with hb
  · simp [hb, sq]
  · have hb1 : b % 2 = 1 := by omega
    simp [hb1, sq, Nat.mul_mod]

private lemma mulBit_mod (a m x b : ℕ) :
    mulBit a m (x % m) b = (x ^ 2 * a ^ (b % 2)) % m := by
  rw [mulBit_eq, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private def powMod8 : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, m => if e = 0 then some (1 % m) else none
  | f + 1, a, e, m =>
    if e = 0 then some (1 % m)
    else match powMod8 f a (e / 256) m with
      | none => none
      | some h =>
        let h := mulBit a m h (e / 128)
        let h := mulBit a m h (e / 64)
        let h := mulBit a m h (e / 32)
        let h := mulBit a m h (e / 16)
        let h := mulBit a m h (e / 8)
        let h := mulBit a m h (e / 4)
        let h := mulBit a m h (e / 2)
        let h := mulBit a m h e
        some h

private lemma powMod8_eq : ∀ fuel a e m v : ℕ,
    powMod8 fuel a e m = some v → v = (a ^ e) % m
  | 0, a, e, m, v, h => by
    simp only [powMod8] at h
    split_ifs at h with h0
    cases h; simp [h0]
  | f + 1, a, e, m, v, h => by
    simp only [powMod8] at h
    split_ifs at h with h0
    · cases h; simp [h0]
    · cases hsub : powMod8 f a (e / 256) m with
      | none => rw [hsub] at h; cases h
      | some half =>
        rw [hsub] at h
        have ih := powMod8_eq f a (e / 256) m half hsub
        dsimp only at h
        cases h
        rw [ih]
        simp only [mulBit_mod]
        have he :
            e = (((((((2 * (e / 256) + (e / 128) % 2) * 2 + (e / 64) % 2) * 2 +
              (e / 32) % 2) * 2 + (e / 16) % 2) * 2 + (e / 8) % 2) * 2 +
              (e / 4) % 2) * 2 + (e / 2) % 2) * 2 + e % 2 := by omega
        conv_rhs => rw [he]
        simp only [pow_add, pow_mul, pow_one]
        congr 1
        ring

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * prodPow rest

private lemma mem_of_prime_dvd_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ {qs : List (ℕ × ℕ)}, (∀ x ∈ qs, x.1.Prime) → q ∣ prodPow qs → ∃ x ∈ qs, q = x.1
  | [], _, hdvd => by
    exfalso
    exact hq.not_dvd_one hdvd
  | (p, e) :: rest, hprimes, hdvd => by
    simp only [prodPow] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hp : p.Prime := hprimes (p, e) (by simp)
      have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      rcases (Nat.dvd_prime hp).mp hqp with hq1 | rfl
      · exact absurd hq1 hq.ne_one
      · exact ⟨(q, e), by simp, rfl⟩
    · rcases mem_of_prime_dvd_prodPow hq (fun x hx => hprimes x (by simp [hx])) h2 with ⟨x, hx, rfl⟩
      exact ⟨x, by simp [hx], rfl⟩

private def checkLucas (p a : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  1 < p &&
  (prodPow qs == p - 1) &&
  (powMod8 20 a (p - 1) p == some 1) &&
  qs.all (fun x =>
    match powMod8 20 a ((p - 1) / x.1) p with
    | some v => v != 1
    | none => false)

private lemma zmod_pow_eq_one_iff {p a e : ℕ} (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ (a ^ e) % p = 1 := by
  haveI : NeZero p := ⟨by omega⟩
  haveI : Fact (1 < p) := ⟨hp⟩
  rw [← Nat.cast_pow, ← ZMod.natCast_zmod_val ((a ^ e : ℕ) : ZMod p)]
  rw [ZMod.val_natCast]
  constructor
  · intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    rw [Nat.mod_mod] at h1
    exact h1
  · intro h
    rw [h]
    simp

private lemma prime_of_checkLucas {p a : ℕ} {qs : List (ℕ × ℕ)}
    (hcheck : checkLucas p a qs = true) (hprimes : ∀ x ∈ qs, x.1.Prime) : p.Prime := by
  simp only [checkLucas, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨hp1, hprod⟩, hpow1⟩, hall⟩
  have hpow1_eq : (a ^ (p - 1)) % p = 1 := (powMod8_eq 20 a (p - 1) p 1 hpow1).symm
  apply lucas_primality p (a : ZMod p)
  · exact (zmod_pow_eq_one_iff hp1).mpr hpow1_eq
  · intro q hq hqd
    rw [← hprod] at hqd
    rcases mem_of_prime_dvd_prodPow hq hprimes hqd with ⟨x, hx, rfl⟩
    have hne := hall x hx
    cases hsub : powMod8 20 a ((p - 1) / x.1) p with
    | none => rw [hsub] at hne; cases hne
    | some v =>
      rw [hsub] at hne
      simp only [bne_iff_ne, ne_eq] at hne
      have hv := powMod8_eq 20 a ((p - 1) / x.1) p v hsub
      intro heq
      apply hne
      rw [hv]
      exact (zmod_pow_eq_one_iff hp1).mp heq

private structure GMod (m : ℕ) where
  re : ZMod m
  im : ZMod m
  deriving DecidableEq

private lemma GMod.ext_iff {m : ℕ} {x y : GMod m} : x = y ↔ x.re = y.re ∧ x.im = y.im := by
  cases x; cases y; simp

private instance (m : ℕ) : Zero (GMod m) := ⟨⟨0, 0⟩⟩
private instance (m : ℕ) : One (GMod m) := ⟨⟨1, 0⟩⟩
private instance (m : ℕ) : Add (GMod m) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance (m : ℕ) : Neg (GMod m) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance (m : ℕ) : Sub (GMod m) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance (m : ℕ) : Mul (GMod m) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance (m : ℕ) : NatCast (GMod m) := ⟨fun n => ⟨n, 0⟩⟩
private instance (m : ℕ) : IntCast (GMod m) := ⟨fun n => ⟨n, 0⟩⟩
private instance (m : ℕ) : SMul ℕ (GMod m) := ⟨fun n x => ⟨n • x.re, n • x.im⟩⟩
private instance (m : ℕ) : SMul ℤ (GMod m) := ⟨fun n x => ⟨n • x.re, n • x.im⟩⟩
private instance (m : ℕ) : Pow (GMod m) ℕ := ⟨fun x n => npowRec n x⟩

private lemma gmod_zero (m : ℕ) : (0 : GMod m) = ⟨0, 0⟩ := rfl
private lemma gmod_one (m : ℕ) : (1 : GMod m) = ⟨1, 0⟩ := rfl
private lemma gmod_neg (m : ℕ) (x : GMod m) : -x = ⟨-x.re, -x.im⟩ := rfl
private lemma gmod_sub (m : ℕ) (x y : GMod m) : x - y = ⟨x.re - y.re, x.im - y.im⟩ := rfl
private lemma gmod_add (m : ℕ) (x y : GMod m) : x + y = ⟨x.re + y.re, x.im + y.im⟩ := rfl
private lemma gmod_mul (m : ℕ) (x y : GMod m) :
    x * y = ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩ := rfl
private lemma gmod_natCast (m n : ℕ) : (n : GMod m) = ⟨n, 0⟩ := rfl
private lemma gmod_intCast (m : ℕ) (n : ℤ) : (n : GMod m) = ⟨n, 0⟩ := rfl
private lemma gmod_nsmul (m n : ℕ) (x : GMod m) : n • x = ⟨n • x.re, n • x.im⟩ := rfl
private lemma gmod_zsmul (m : ℕ) (n : ℤ) (x : GMod m) : n • x = ⟨n • x.re, n • x.im⟩ := rfl

private instance (m : ℕ) : CommRing (GMod m) where
  add_assoc a b c := by
    rw [gmod_add, gmod_add, gmod_add, gmod_add]
    apply GMod.ext_iff.mpr; constructor <;> ring
  zero_add a := by
    rw [gmod_zero, gmod_add]
    apply GMod.ext_iff.mpr; constructor <;> ring
  add_zero a := by
    rw [gmod_zero, gmod_add]
    apply GMod.ext_iff.mpr; constructor <;> ring
  nsmul := (· • ·)
  nsmul_zero a := by
    rw [gmod_nsmul, gmod_zero]
    apply GMod.ext_iff.mpr; constructor <;> simp
  nsmul_succ n a := by
    rw [gmod_nsmul, gmod_nsmul, gmod_add]
    apply GMod.ext_iff.mpr; constructor <;> (simp; ring)
  add_comm a b := by
    rw [gmod_add, gmod_add]
    apply GMod.ext_iff.mpr; constructor <;> ring
  zsmul := (· • ·)
  zsmul_zero' a := by
    rw [gmod_zsmul, gmod_zero]
    apply GMod.ext_iff.mpr; constructor <;> simp
  zsmul_succ' n a := by
    rw [gmod_zsmul, gmod_zsmul, gmod_add]
    apply GMod.ext_iff.mpr; constructor <;> (simp; ring)
  zsmul_neg' n a := by
    rw [gmod_zsmul, gmod_zsmul, gmod_neg]
    apply GMod.ext_iff.mpr
    constructor <;> (simp [Int.negSucc_eq]; ring)
  neg_add_cancel a := by
    rw [gmod_neg, gmod_add, gmod_zero]
    apply GMod.ext_iff.mpr; constructor <;> ring
  sub_eq_add_neg a b := by
    rw [gmod_sub, gmod_neg, gmod_add]
    apply GMod.ext_iff.mpr; constructor <;> ring
  left_distrib a b c := by
    rw [gmod_mul, gmod_add, gmod_mul, gmod_mul, gmod_add]
    apply GMod.ext_iff.mpr; constructor <;> ring
  right_distrib a b c := by
    rw [gmod_mul, gmod_add, gmod_mul, gmod_mul, gmod_add]
    apply GMod.ext_iff.mpr; constructor <;> ring
  zero_mul a := by
    rw [gmod_zero, gmod_mul]; apply GMod.ext_iff.mpr; constructor <;> ring
  mul_zero a := by
    rw [gmod_zero, gmod_mul]; apply GMod.ext_iff.mpr; constructor <;> ring
  mul_assoc a b c := by
    rw [gmod_mul, gmod_mul, gmod_mul, gmod_mul]; apply GMod.ext_iff.mpr; constructor <;> ring
  one_mul a := by
    rw [gmod_one, gmod_mul]; apply GMod.ext_iff.mpr; constructor <;> ring
  mul_one a := by
    rw [gmod_one, gmod_mul]; apply GMod.ext_iff.mpr; constructor <;> ring
  mul_comm a b := by
    rw [gmod_mul, gmod_mul]; apply GMod.ext_iff.mpr; constructor <;> ring
  natCast := Nat.cast
  natCast_zero := by rw [gmod_natCast, gmod_zero]; apply GMod.ext_iff.mpr; simp
  natCast_succ n := by rw [gmod_natCast, gmod_natCast, gmod_one, gmod_add]; apply GMod.ext_iff.mpr; simp
  intCast := Int.cast
  intCast_ofNat n := by rw [gmod_intCast, gmod_natCast]; apply GMod.ext_iff.mpr; exact ⟨Int.cast_natCast n, rfl⟩
  intCast_negSucc n := by rw [gmod_intCast, gmod_neg, gmod_natCast]; apply GMod.ext_iff.mpr; exact ⟨Int.cast_negSucc n, by simp⟩

private lemma gmod_charP (q : ℕ) [NeZero q] : CharP (GMod q) q where
  cast_eq_zero_iff n := by
    rw [GMod.ext_iff]
    change (n : ZMod q) = 0 ∧ (0 : ZMod q) = 0 ↔ q ∣ n
    simp [ZMod.natCast_eq_zero_iff]

private def gmulMod (m : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  ((a.1 * b.1 + (m - (a.2 * b.2) % m)) % m, (a.1 * b.2 + a.2 * b.1) % m)

private lemma gmulMod_spec (m : ℕ) (hm : 0 < m) (a b : ℕ × ℕ) :
    ((⟨((gmulMod m a b).1 : ZMod m), ((gmulMod m a b).2 : ZMod m)⟩ : GMod m)) =
      (⟨(a.1 : ZMod m), (a.2 : ZMod m)⟩ : GMod m) * ⟨(b.1 : ZMod m), (b.2 : ZMod m)⟩ := by
  haveI : NeZero m := ⟨by omega⟩
  apply GMod.ext_iff.mpr
  constructor
  · simp only [gmulMod]
    have hlt : (a.2 * b.2) % m < m := Nat.mod_lt _ hm
    have hle : (a.2 * b.2) % m ≤ m := Nat.le_of_lt hlt
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, gmod_mul]
    simp [sub_eq_add_neg]
  · simp only [gmulMod]
    rw [ZMod.natCast_mod]
    push_cast
    rfl

private def gmulBit (m : ℕ) (a acc : ℕ × ℕ) (b : ℕ) : ℕ × ℕ :=
  let s := gmulMod m acc acc
  if b % 2 = 0 then s else gmulMod m s a

private lemma gmulBit_spec (m : ℕ) (hm : 0 < m) (a acc : ℕ × ℕ) (b : ℕ) :
    ((⟨((gmulBit m a acc b).1 : ZMod m), ((gmulBit m a acc b).2 : ZMod m)⟩ : GMod m)) =
      (⟨(acc.1 : ZMod m), (acc.2 : ZMod m)⟩ : GMod m) ^ 2 *
      (⟨(a.1 : ZMod m), (a.2 : ZMod m)⟩ : GMod m) ^ (b % 2) := by
  unfold gmulBit
  split_ifs with hb
  · rw [gmulMod_spec m hm, hb]
    simp [sq]
  · have hb1 : b % 2 = 1 := by omega
    rw [gmulMod_spec m hm, gmulMod_spec m hm, hb1]
    simp [sq]

private def gpowMod8 : ℕ → ℕ → ℕ × ℕ → ℕ → Option (ℕ × ℕ)
  | 0, m, _, e => if e = 0 then some (1 % m, 0) else none
  | f + 1, m, a, e =>
    if e = 0 then some (1 % m, 0)
    else match gpowMod8 f m a (e / 256) with
      | none => none
      | some h =>
        let h := gmulBit m a h (e / 128)
        let h := gmulBit m a h (e / 64)
        let h := gmulBit m a h (e / 32)
        let h := gmulBit m a h (e / 16)
        let h := gmulBit m a h (e / 8)
        let h := gmulBit m a h (e / 4)
        let h := gmulBit m a h (e / 2)
        let h := gmulBit m a h e
        some h

private lemma gpowMod8_spec : ∀ fuel m : ℕ, 0 < m → ∀ a : ℕ × ℕ, ∀ e : ℕ, ∀ res : ℕ × ℕ,
    gpowMod8 fuel m a e = some res →
    ((⟨(res.1 : ZMod m), (res.2 : ZMod m)⟩ : GMod m)) =
      (⟨(a.1 : ZMod m), (a.2 : ZMod m)⟩ : GMod m) ^ e
  | 0, m, hm, a, e, res, h => by
    haveI : NeZero m := ⟨by omega⟩
    simp only [gpowMod8] at h
    split_ifs at h with h0
    · cases h
      subst h0
      apply GMod.ext_iff.mpr
      rw [pow_zero, gmod_one]
      try simp
  | f + 1, m, hm, a, e, res, h => by
    haveI : NeZero m := ⟨by omega⟩
    simp only [gpowMod8] at h
    split_ifs at h with h0
    · cases h
      subst h0
      apply GMod.ext_iff.mpr
      rw [pow_zero, gmod_one]
      try simp
    · cases hsub : gpowMod8 f m a (e / 256) with
      | none => rw [hsub] at h; cases h
      | some half =>
        rw [hsub] at h
        have ih := gpowMod8_spec f m hm a (e / 256) half hsub
        dsimp only at h
        cases h
        simp only [gmulBit_spec m hm]
        rw [ih]
        have he :
            e = (((((((2 * (e / 256) + (e / 128) % 2) * 2 + (e / 64) % 2) * 2 +
              (e / 32) % 2) * 2 + (e / 16) % 2) * 2 + (e / 8) % 2) * 2 +
              (e / 4) % 2) * 2 + (e / 2) % 2) * 2 + e % 2 := by omega
        conv_rhs => rw [he]
        simp only [pow_add, pow_mul, pow_one]
        ring

private def checkGauss (p x0 y0 : ℕ) (qs : List (ℕ × ℕ × Bool × ℕ)) : Bool :=
  1 < p &&
  (p % 2 == 1) &&
  ((x0 * x0 + y0 * y0) % p == 1) &&
  (prodPow (qs.map (fun x => (x.1, x.2.1))) == p + 1) &&
  (gpowMod8 35 p (x0, y0) (p + 1) == some (1, 0)) &&
  qs.all (fun x =>
    match gpowMod8 35 p (x0, y0) ((p + 1) / x.1) with
    | none => false
    | some r =>
      if x.2.2.1 then (x.2.2.2 * (r.1 + (p - 1))) % p == 1
      else (x.2.2.2 * r.2) % p == 1)

private lemma gmod_pow_prime_eq {q : ℕ} (hq : q.Prime) (z : GMod q) (hnorm : z.re ^ 2 + z.im ^ 2 = 1) :
    (q % 4 = 1 → z ^ (q - 1) = 1) ∧ (q % 4 = 3 → z ^ (q + 1) = 1) := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : CharP (GMod q) q := gmod_charP q
  let i : GMod q := ⟨0, 1⟩
  have hi2 : i * i = -1 := by
    apply GMod.ext_iff.mpr
    rw [gmod_mul, gmod_neg, gmod_one]
    constructor <;> simp [i]
  have hi4 : i ^ 4 = 1 := by
    calc i ^ 4 = (i * i) * (i * i) := by ring
      _ = (-1) * (-1) := by rw [hi2]
      _ = 1 := by ring
  have hz : z = ⟨z.re, 0⟩ + ⟨z.im, 0⟩ * i := by
    apply GMod.ext_iff.mpr
    rw [gmod_add, gmod_mul]
    constructor <;> simp [i]
  have hz_pow : z ^ q = ⟨z.re, 0⟩ + ⟨z.im, 0⟩ * i ^ q := by
    conv_lhs => rw [hz]
    rw [add_pow_char, mul_pow]
    have hre : (⟨z.re, 0⟩ : GMod q) ^ q = ⟨z.re, 0⟩ := by
      have hpow : ∀ n : ℕ, (⟨z.re, 0⟩ : GMod q) ^ n = ⟨z.re ^ n, 0⟩ := by
        intro n
        induction n with
        | zero => apply GMod.ext_iff.mpr; rw [pow_zero, gmod_one]; simp
        | succ n ihn =>
          rw [pow_succ, ihn, gmod_mul]
          apply GMod.ext_iff.mpr
          constructor <;> simp [pow_succ]
      rw [hpow, ZMod.pow_card]
    have him : (⟨z.im, 0⟩ : GMod q) ^ q = ⟨z.im, 0⟩ := by
      have hpow : ∀ n : ℕ, (⟨z.im, 0⟩ : GMod q) ^ n = ⟨z.im ^ n, 0⟩ := by
        intro n
        induction n with
        | zero => apply GMod.ext_iff.mpr; rw [pow_zero, gmod_one]; simp
        | succ n ihn =>
          rw [pow_succ, ihn, gmod_mul]
          apply GMod.ext_iff.mpr
          constructor <;> simp [pow_succ]
      rw [hpow, ZMod.pow_card]
    rw [hre, him]
  let zbar : GMod q := ⟨z.re, -z.im⟩
  have hzbar : z * zbar = 1 := by
    apply GMod.ext_iff.mpr
    rw [gmod_mul, gmod_one]
    constructor
    · simp only [zbar]
      linear_combination hnorm
    · simp [zbar]; ring
  constructor
  · intro h1
    have hdiv : q = 4 * (q / 4) + 1 := by omega
    have hiq : i ^ q = i := by
      calc i ^ q = i ^ (4 * (q / 4) + 1) := congrArg (i ^ ·) hdiv
        _ = (i ^ 4) ^ (q / 4) * i := by rw [pow_add, pow_mul, pow_one]
        _ = 1 ^ (q / 4) * i := by rw [hi4]
        _ = i := by simp
    have hzq : z ^ q = z := by rw [hz_pow, hiq, ← hz]
    have hqpos : 1 ≤ q := hq.one_lt.le
    calc z ^ (q - 1) = z ^ (q - 1) * (z * zbar) := by rw [hzbar, mul_one]
      _ = (z ^ (q - 1) * z) * zbar := by ring
      _ = z ^ q * zbar := by rw [← pow_succ, Nat.sub_add_cancel hqpos]
      _ = z * zbar := by rw [hzq]
      _ = 1 := hzbar
  · intro h3
    have hdiv : q = 4 * (q / 4) + 3 := by omega
    have hiq : i ^ q = -i := by
      calc i ^ q = i ^ (4 * (q / 4) + 3) := congrArg (i ^ ·) hdiv
        _ = (i ^ 4) ^ (q / 4) * (i * i * i) := by rw [pow_add, pow_mul]; ring
        _ = 1 ^ (q / 4) * ((-1) * i) := by rw [hi4, hi2]
        _ = -i := by ring
    have hzq : z ^ q = zbar := by
      rw [hz_pow, hiq]
      apply GMod.ext_iff.mpr
      rw [gmod_add, gmod_mul, gmod_neg]
      constructor <;> simp [zbar, i]
    rw [pow_succ, hzq]
    rw [mul_comm, hzbar]

private lemma prime_of_checkGauss {p x0 y0 : ℕ} {qs : List (ℕ × ℕ × Bool × ℕ)}
    (hcheck : checkGauss p x0 y0 qs = true) (hprimes : ∀ x ∈ qs, x.1.Prime) : p.Prime := by
  simp only [checkGauss, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hp1, hpodd⟩, hnorm_mod⟩, hprod⟩, hgpow⟩, hall⟩
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq_gt1 : 1 < q := hq.one_lt
  have hdvd : q ∣ p := Nat.minFac_dvd p
  have hq_le : q ≤ p := Nat.le_of_dvd (by omega) hdvd
  have hq2 : q ≠ 2 := by
    intro heq
    rw [heq] at hdvd
    omega
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by
    have hodd : q % 2 = 1 := (hq.eq_two_or_odd.resolve_left hq2)
    omega
  haveI : NeZero p := ⟨by omega⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  let f : GMod p →+* GMod q :=
    { toFun := fun x => ⟨ZMod.castHom hdvd (ZMod q) x.re, ZMod.castHom hdvd (ZMod q) x.im⟩
      map_one' := by apply GMod.ext_iff.mpr; rw [gmod_one, gmod_one]; exact ⟨map_one _, map_zero _⟩
      map_mul' := fun a b => by
        apply GMod.ext_iff.mpr
        rw [gmod_mul, gmod_mul]
        simp [map_sub, map_add, map_mul]
      map_zero' := by apply GMod.ext_iff.mpr; rw [gmod_zero, gmod_zero]; exact ⟨map_zero _, map_zero _⟩
      map_add' := fun a b => by
        apply GMod.ext_iff.mpr
        rw [gmod_add, gmod_add]
        simp [map_add] }
  let zp : GMod p := ⟨x0, y0⟩
  let zq : GMod q := f zp
  have hnorm_q : zq.re ^ 2 + zq.im ^ 2 = 1 := by
    have hnorm_p : zp.re ^ 2 + zp.im ^ 2 = 1 := by
      have h1 : ((x0 * x0 + y0 * y0 : ℕ) : ZMod p) = 1 := by
        rw [← ZMod.natCast_mod, hnorm_mod]
        simp
      simpa [zp, sq] using h1
    have h1 := congrArg (ZMod.castHom hdvd (ZMod q)) hnorm_p
    rw [map_add, map_pow, map_pow, map_one] at h1
    exact h1
  have hzp_pow : zp ^ (p + 1) = 1 := by
    have hs := gpowMod8_spec 35 p (by omega) (x0, y0) (p + 1) (1, 0) hgpow
    have h10 : (⟨((1 : ℕ) : ZMod p), ((0 : ℕ) : ZMod p)⟩ : GMod p) = 1 := by
      apply GMod.ext_iff.mpr; rw [gmod_one]; simp
    rw [← hs, h10]
  have hzq_pow : zq ^ (p + 1) = 1 := by
    change (f zp) ^ (p + 1) = 1
    rw [← map_pow, hzp_pow, map_one]
  have hzq_div : ∀ r : ℕ, r.Prime → r ∣ p + 1 → zq ^ ((p + 1) / r) ≠ 1 := by
    intro r hr hrd
    rw [← hprod] at hrd
    have hprimes_map : ∀ y ∈ qs.map (fun x => (x.1, x.2.1)), y.1.Prime := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hprimes x hx
    rcases mem_of_prime_dvd_prodPow hr hprimes_map hrd with ⟨y, hy, hyr⟩
    rcases List.mem_map.mp hy with ⟨x, hx, hxy⟩
    have hx1 : x.1 = r := by rw [hyr]; exact congrArg Prod.fst hxy
    have hgcd := hall x hx
    rw [hx1] at hgcd
    cases hsub : gpowMod8 35 p (x0, y0) ((p + 1) / r) with
    | none => rw [hsub] at hgcd; cases hgcd
    | some res =>
      rw [hsub] at hgcd
      have hs := gpowMod8_spec 35 p (by omega) (x0, y0) ((p + 1) / r) res hsub
      have hfq : zq ^ ((p + 1) / r) = ⟨(res.1 : ZMod q), (res.2 : ZMod q)⟩ := by
        change (f zp) ^ ((p + 1) / r) = _
        rw [← map_pow, ← hs]
        apply GMod.ext_iff.mpr
        constructor <;> simp [f, ZMod.cast_natCast hdvd]
      rw [hfq]
      intro heq
      rw [GMod.ext_iff] at heq
      rcases heq with ⟨hre, him⟩
      change (res.1 : ZMod q) = 1 at hre
      change (res.2 : ZMod q) = 0 at him
      dsimp only at hgcd
      split_ifs at hgcd
      · have hdvd1 : q ∣ res.1 + (p - 1) := by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ p), hre,
            (ZMod.natCast_eq_zero_iff p q).mpr hdvd]
          ring
        simp only [beq_iff_eq] at hgcd
        have hmod : (x.2.2.2 * (res.1 + (p - 1))) % q = 1 % q := by
          have h1 : x.2.2.2 * (res.1 + (p - 1)) = p * (x.2.2.2 * (res.1 + (p - 1)) / p) + 1 := by
            have := Nat.div_add_mod (x.2.2.2 * (res.1 + (p - 1))) p
            omega
          rw [h1]
          have hqp : q ∣ p * (x.2.2.2 * (res.1 + (p - 1)) / p) := dvd_mul_of_dvd_left hdvd _
          rcases hqp with ⟨k, hk⟩
          rw [hk, Nat.mul_add_mod]
        have hmod0 : (x.2.2.2 * (res.1 + (p - 1))) % q = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd1 _)
        rw [hmod0] at hmod
        have hq1 : 1 % q = 1 := Nat.mod_eq_of_lt hq_gt1
        omega
      · have hdvd2 : q ∣ res.2 := (ZMod.natCast_eq_zero_iff _ _).mp him
        simp only [beq_iff_eq] at hgcd
        have hmod : (x.2.2.2 * res.2) % q = 1 % q := by
          have h1 : x.2.2.2 * res.2 = p * (x.2.2.2 * res.2 / p) + 1 := by
            have := Nat.div_add_mod (x.2.2.2 * res.2) p
            omega
          rw [h1]
          have hqp : q ∣ p * (x.2.2.2 * res.2 / p) := dvd_mul_of_dvd_left hdvd _
          rcases hqp with ⟨k, hk⟩
          rw [hk, Nat.mul_add_mod]
        have hmod0 : (x.2.2.2 * res.2) % q = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd2 _)
        rw [hmod0] at hmod
        have hq1 : 1 % q = 1 := Nat.mod_eq_of_lt hq_gt1
        omega
  have hord : orderOf zq = p + 1 :=
    orderOf_eq_of_pow_and_pow_div_prime (by omega) hzq_pow hzq_div
  have hm := gmod_pow_prime_eq hq zq hnorm_q
  have hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ q + 1 ∧ zq ^ m = 1 := by
    rcases hq4 with h1 | h3
    · exact ⟨q - 1, by omega, by omega, hm.1 h1⟩
    · exact ⟨q + 1, by omega, le_rfl, hm.2 h3⟩
  rcases hex with ⟨m, hm1, hmq, hzm⟩
  have hdvd_m : p + 1 ∣ m := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hzm
  have hle_m : p + 1 ≤ m := Nat.le_of_dvd hm1 hdvd_m
  have hp_eq_q : p = q := by omega
  rw [hp_eq_q]
  exact hq

private def blockRec (n k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | k + 1 => blockRec n k * (n + k)

private lemma blockRec_eq (n k : ℕ) : blockRec n k = block n k := by
  induction k with
  | zero => simp [blockRec, block]
  | succ k ih => simp [blockRec, block, Finset.prod_range_succ, ih]

private def Target (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (block n k - 1).Prime

private lemma mk_wit (n k p : ℕ) (hk : 1 ≤ k) (hrec : blockRec n k - 1 = p) (hp : p.Prime) :
    Target n := by
  refine ⟨k, hk, ?_⟩
  rw [← blockRec_eq, hrec]
  exact hp

set_option maxRecDepth 8192 in
private lemma pr_0 : Nat.Prime 10099 := by
  apply prime_of_checkLucas (p := 10099) (a := 2) (qs := [(2, 1), (3, 3), (11, 1), (17, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_1 : Nat.Prime 12143 := by
  apply prime_of_checkLucas (p := 12143) (a := 10) (qs := [(2, 1), (13, 1), (467, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_2 : Nat.Prime 13799 := by
  apply prime_of_checkLucas (p := 13799) (a := 7) (qs := [(2, 1), (6899, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_3 : Nat.Prime 10709 := by
  apply prime_of_checkLucas (p := 10709) (a := 2) (qs := [(2, 2), (2677, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_4 : Nat.Prime 21419 := by
  apply prime_of_checkLucas (p := 21419) (a := 2) (qs := [(2, 1), (10709, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_3
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_5 : Nat.Prime 42839 := by
  apply prime_of_checkLucas (p := 42839) (a := 11) (qs := [(2, 1), (21419, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_4
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_6 : Nat.Prime 54833 := by
  apply prime_of_checkLucas (p := 54833) (a := 3) (qs := [(2, 4), (23, 1), (149, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_7 : Nat.Prime 34439 := by
  apply prime_of_checkLucas (p := 34439) (a := 11) (qs := [(2, 1), (67, 1), (257, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_8 : Nat.Prime 68879 := by
  apply prime_of_checkLucas (p := 68879) (a := 13) (qs := [(2, 1), (34439, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_7
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_9 : Nat.Prime 110543 := by
  apply prime_of_checkLucas (p := 110543) (a := 5) (qs := [(2, 1), (19, 1), (2909, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_10 : Nat.Prime 195053 := by
  apply prime_of_checkLucas (p := 195053) (a := 2) (qs := [(2, 2), (11, 2), (13, 1), (31, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_11 : Nat.Prime 205319 := by
  apply prime_of_checkLucas (p := 205319) (a := 7) (qs := [(2, 1), (251, 1), (409, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_12 : Nat.Prime 262079 := by
  apply prime_of_checkLucas (p := 262079) (a := 11) (qs := [(2, 1), (59, 1), (2221, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_13 : Nat.Prime 21433 := by
  apply prime_of_checkLucas (p := 21433) (a := 5) (qs := [(2, 3), (3, 1), (19, 1), (47, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_14 : Nat.Prime 342929 := by
  apply prime_of_checkLucas (p := 342929) (a := 3) (qs := [(2, 4), (21433, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_13
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_15 : Nat.Prime 438899 := by
  apply prime_of_checkLucas (p := 438899) (a := 2) (qs := [(2, 1), (31, 1), (7079, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_16 : Nat.Prime 657719 := by
  apply prime_of_checkLucas (p := 657719) (a := 17) (qs := [(2, 1), (47, 1), (6997, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_17 : Nat.Prime 235273 := by
  apply prime_of_checkLucas (p := 235273) (a := 5) (qs := [(2, 3), (3, 1), (9803, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_18 : Nat.Prime 941093 := by
  apply prime_of_checkLucas (p := 941093) (a := 2) (qs := [(2, 2), (235273, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_17
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_19 : Nat.Prime 23593 := by
  apply prime_of_checkLucas (p := 23593) (a := 5) (qs := [(2, 3), (3, 1), (983, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_20 : Nat.Prime 3916439 := by
  apply prime_of_checkLucas (p := 3916439) (a := 7) (qs := [(2, 1), (83, 1), (23593, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_19
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_21 : Nat.Prime 1624349 := by
  apply prime_of_checkLucas (p := 1624349) (a := 2) (qs := [(2, 2), (11, 1), (19, 1), (29, 1), (67, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_22 : Nat.Prime 3248699 := by
  apply prime_of_checkLucas (p := 3248699) (a := 2) (qs := [(2, 1), (1624349, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_21
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_23 : Nat.Prime 6497399 := by
  apply prime_of_checkLucas (p := 6497399) (a := 19) (qs := [(2, 1), (3248699, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_22
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_24 : Nat.Prime 1399609 := by
  apply prime_of_checkLucas (p := 1399609) (a := 11) (qs := [(2, 3), (3, 2), (7, 1), (2777, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_25 : Nat.Prime 30791399 := by
  apply prime_of_checkLucas (p := 30791399) (a := 7) (qs := [(2, 1), (11, 1), (1399609, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_24
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_26 : Nat.Prime 210491 := by
  apply prime_of_checkLucas (p := 210491) (a := 6) (qs := [(2, 1), (5, 1), (7, 1), (31, 1), (97, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_27 : Nat.Prime 23154011 := by
  apply prime_of_checkLucas (p := 23154011) (a := 2) (qs := [(2, 1), (5, 1), (11, 1), (210491, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_26
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_28 : Nat.Prime 46308023 := by
  apply prime_of_checkLucas (p := 46308023) (a := 5) (qs := [(2, 1), (23154011, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_27
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_29 : Nat.Prime 3659401 := by
  apply prime_of_checkLucas (p := 3659401) (a := 71) (qs := [(2, 3), (3, 2), (5, 2), (19, 1), (107, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_30 : Nat.Prime 36594011 := by
  apply prime_of_checkLucas (p := 36594011) (a := 2) (qs := [(2, 1), (5, 1), (3659401, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_29
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_31 : Nat.Prime 73188023 := by
  apply prime_of_checkLucas (p := 73188023) (a := 5) (qs := [(2, 1), (36594011, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_30
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_32 : Nat.Prime 24133 := by
  apply prime_of_checkLucas (p := 24133) (a := 6) (qs := [(2, 2), (3, 1), (2011, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_33 : Nat.Prime 76405079 := by
  apply prime_of_checkLucas (p := 76405079) (a := 7) (qs := [(2, 1), (1583, 1), (24133, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_32
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_34 : Nat.Prime 66791 := by
  apply prime_of_checkLucas (p := 66791) (a := 7) (qs := [(2, 1), (5, 1), (6679, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_35 : Nat.Prime 86694719 := by
  apply prime_of_checkLucas (p := 86694719) (a := 11) (qs := [(2, 1), (11, 1), (59, 1), (66791, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_34
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_36 : Nat.Prime 280513 := by
  apply prime_of_checkLucas (p := 280513) (a := 5) (qs := [(2, 6), (3, 2), (487, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_37 : Nat.Prime 484165439 := by
  apply prime_of_checkLucas (p := 484165439) (a := 7) (qs := [(2, 1), (863, 1), (280513, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_36
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_38 : Nat.Prime 968330879 := by
  apply prime_of_checkLucas (p := 968330879) (a := 23) (qs := [(2, 1), (484165439, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_37
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_39 : Nat.Prime 43093 := by
  apply prime_of_checkLucas (p := 43093) (a := 5) (qs := [(2, 2), (3, 4), (7, 1), (19, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_40 : Nat.Prime 172373 := by
  apply prime_of_checkLucas (p := 172373) (a := 2) (qs := [(2, 2), (43093, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_39
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_41 : Nat.Prime 7584413 := by
  apply prime_of_checkLucas (p := 7584413) (a := 2) (qs := [(2, 2), (11, 1), (172373, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_40
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_42 : Nat.Prime 1562389079 := by
  apply prime_of_checkLucas (p := 1562389079) (a := 11) (qs := [(2, 1), (103, 1), (7584413, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_41
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_43 : Nat.Prime 343061 := by
  apply prime_of_checkLucas (p := 343061) (a := 3) (qs := [(2, 2), (5, 1), (17, 1), (1009, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_44 : Nat.Prime 1742063759 := by
  apply prime_of_checkLucas (p := 1742063759) (a := 7) (qs := [(2, 1), (2539, 1), (343061, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_43
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_45 : Nat.Prime 3484127519 := by
  apply prime_of_checkLucas (p := 3484127519) (a := 11) (qs := [(2, 1), (1742063759, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_44
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_46 : Nat.Prime 7696123 := by
  apply prime_of_checkLucas (p := 7696123) (a := 2) (qs := [(2, 1), (3, 1), (7, 1), (23, 1), (31, 1), (257, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_47 : Nat.Prime 4648458293 := by
  apply prime_of_checkLucas (p := 4648458293) (a := 2) (qs := [(2, 2), (151, 1), (7696123, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_46
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_48 : Nat.Prime 1515397403519 := by
  apply prime_of_checkLucas (p := 1515397403519) (a := 17) (qs := [(2, 1), (163, 1), (4648458293, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_47
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_49 : Nat.Prime 266239 := by
  apply prime_of_checkLucas (p := 266239) (a := 6) (qs := [(2, 1), (3, 2), (7, 1), (2113, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_50 : Nat.Prime 160808357 := by
  apply prime_of_checkLucas (p := 160808357) (a := 2) (qs := [(2, 2), (151, 1), (266239, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_49
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_51 : Nat.Prime 3859400569 := by
  apply prime_of_checkLucas (p := 3859400569) (a := 7) (qs := [(2, 3), (3, 1), (160808357, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_50
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_52 : Nat.Prime 20925669885119 := by
  apply prime_of_checkLucas (p := 20925669885119) (a := 17) (qs := [(2, 1), (2711, 1), (3859400569, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_51
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_53 : Nat.Prime 3410507 := by
  apply prime_of_checkLucas (p := 3410507) (a := 2) (qs := [(2, 1), (11, 2), (17, 1), (829, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_54 : Nat.Prime 22828003511039 := by
  apply prime_of_checkLucas (p := 22828003511039) (a := 11) (qs := [(2, 1), (11, 1), (19, 1), (67, 1), (239, 1), (3410507, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_53
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_55 : Nat.Prime 55663 := by
  apply prime_of_checkLucas (p := 55663) (a := 3) (qs := [(2, 1), (3, 1), (9277, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_56 : Nat.Prime 117731 := by
  apply prime_of_checkLucas (p := 117731) (a := 2) (qs := [(2, 1), (5, 1), (61, 1), (193, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_57 : Nat.Prime 47747057117759 := by
  apply prime_of_checkLucas (p := 47747057117759) (a := 17) (qs := [(2, 1), (3643, 1), (55663, 1), (117731, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_55
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_56
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_58 : Nat.Prime 42019 := by
  apply prime_of_checkLucas (p := 42019) (a := 2) (qs := [(2, 1), (3, 1), (47, 1), (149, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_59 : Nat.Prime 420191 := by
  apply prime_of_checkLucas (p := 420191) (a := 7) (qs := [(2, 1), (5, 1), (42019, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_58
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_60 : Nat.Prime 319321 := by
  apply prime_of_checkLucas (p := 319321) (a := 17) (qs := [(2, 3), (3, 2), (5, 1), (887, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_61 : Nat.Prime 91964449 := by
  apply prime_of_checkLucas (p := 91964449) (a := 7) (qs := [(2, 5), (3, 2), (319321, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_60
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_62 : Nat.Prime 77285267579519 := by
  apply prime_of_checkLucas (p := 77285267579519) (a := 41) (qs := [(2, 1), (420191, 1), (91964449, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_59
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_61
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_63 : Nat.Prime 13627 := by
  apply prime_of_checkLucas (p := 13627) (a := 2) (qs := [(2, 1), (3, 2), (757, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_64 : Nat.Prime 18587 := by
  apply prime_of_checkLucas (p := 18587) (a := 2) (qs := [(2, 1), (9293, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_65 : Nat.Prime 1784353 := by
  apply prime_of_checkLucas (p := 1784353) (a := 15) (qs := [(2, 5), (3, 1), (18587, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_64
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_66 : Nat.Prime 243153783311 := by
  apply prime_of_checkLucas (p := 243153783311) (a := 17) (qs := [(2, 1), (5, 1), (13627, 1), (1784353, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_63
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_65
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_67 : Nat.Prime 257256702743039 := by
  apply prime_of_checkLucas (p := 257256702743039) (a := 23) (qs := [(2, 1), (23, 2), (243153783311, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_66
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_68 : Nat.Prime 382763 := by
  apply prime_of_checkLucas (p := 382763) (a := 2) (qs := [(2, 1), (97, 1), (1973, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_69 : Nat.Prime 24107944793 := by
  apply prime_of_checkLucas (p := 24107944793) (a := 3) (qs := [(2, 3), (7873, 1), (382763, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_68
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_70 : Nat.Prime 5339572260422399 := by
  apply prime_of_checkLucas (p := 5339572260422399) (a := 23) (qs := [(2, 1), (59, 1), (1877, 1), (24107944793, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_69
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_71 : Nat.Prime 84377 := by
  apply prime_of_checkLucas (p := 84377) (a := 3) (qs := [(2, 3), (53, 1), (199, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_72 : Nat.Prime 582181 := by
  apply prime_of_checkLucas (p := 582181) (a := 2) (qs := [(2, 2), (3, 1), (5, 1), (31, 1), (313, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_73 : Nat.Prime 66381441983 := by
  apply prime_of_checkLucas (p := 66381441983) (a := 5) (qs := [(2, 1), (47, 1), (1213, 1), (582181, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_72
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_74 : Nat.Prime 2788020563287 := by
  apply prime_of_checkLucas (p := 2788020563287) (a := 3) (qs := [(2, 1), (3, 1), (7, 1), (66381441983, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_73
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_75 : Nat.Prime 470489622136934399 := by
  apply prime_of_checkLucas (p := 470489622136934399) (a := 29) (qs := [(2, 1), (84377, 1), (2788020563287, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_71
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_74
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_76 : Nat.Prime 11927 := by
  apply prime_of_checkLucas (p := 11927) (a := 5) (qs := [(2, 1), (67, 1), (89, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_77 : Nat.Prime 10716421099 := by
  apply prime_of_checkLucas (p := 10716421099) (a := 3) (qs := [(2, 1), (3, 1), (29, 1), (239, 1), (439, 1), (587, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_78 : Nat.Prime 40422340385429 := by
  apply prime_of_checkLucas (p := 40422340385429) (a := 2) (qs := [(2, 2), (23, 1), (41, 1), (10716421099, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_77
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_79 : Nat.Prime 51104428900363238399 := by
  apply prime_of_checkLucas (p := 51104428900363238399) (a := 19) (qs := [(2, 1), (53, 1), (11927, 1), (40422340385429, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_76
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_78
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_80 : Nat.Prime 102208857800726476799 := by
  apply prime_of_checkLucas (p := 102208857800726476799) (a := 19) (qs := [(2, 1), (51104428900363238399, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_79
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_81 : Nat.Prime 8060497 := by
  apply prime_of_checkLucas (p := 8060497) (a := 15) (qs := [(2, 4), (3, 1), (31, 1), (5417, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_82 : Nat.Prime 150203 := by
  apply prime_of_checkLucas (p := 150203) (a := 2) (qs := [(2, 1), (13, 1), (53, 1), (109, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_83 : Nat.Prime 131093273123 := by
  apply prime_of_checkLucas (p := 131093273123) (a := 2) (qs := [(2, 1), (7, 1), (31, 1), (2011, 1), (150203, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_82
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_84 : Nat.Prime 483958036105479935999 := by
  apply prime_of_checkLucas (p := 483958036105479935999) (a := 31) (qs := [(2, 1), (229, 1), (8060497, 1), (131093273123, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_81
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_83
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_85 : Nat.Prime 986207 := by
  apply prime_of_checkLucas (p := 986207) (a := 5) (qs := [(2, 1), (13, 1), (83, 1), (457, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_86 : Nat.Prime 336621041 := by
  apply prime_of_checkLucas (p := 336621041) (a := 3) (qs := [(2, 4), (5, 1), (7, 1), (97, 1), (6197, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_87 : Nat.Prime 659103998279 := by
  apply prime_of_checkLucas (p := 659103998279) (a := 11) (qs := [(2, 1), (11, 1), (89, 1), (336621041, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_86
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_88 : Nat.Prime 554965566550919 := by
  apply prime_of_checkLucas (p := 554965566550919) (a := 17) (qs := [(2, 1), (421, 1), (659103998279, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_87
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_89 : Nat.Prime 104333526511572773 := by
  apply prime_of_checkLucas (p := 104333526511572773) (a := 2) (qs := [(2, 2), (47, 1), (554965566550919, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_88
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_90 : Nat.Prime 208667053023145547 := by
  apply prime_of_checkLucas (p := 208667053023145547) (a := 2) (qs := [(2, 1), (104333526511572773, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_89
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_91 : Nat.Prime 53916693990528892723199999 := by
  apply prime_of_checkLucas (p := 53916693990528892723199999) (a := 47) (qs := [(2, 1), (131, 1), (986207, 1), (208667053023145547, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_85
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_90
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_92 : Nat.Prime 529979 := by
  apply prime_of_checkLucas (p := 529979) (a := 2) (qs := [(2, 1), (193, 1), (1373, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_93 : Nat.Prime 20924440085561 := by
  apply prime_of_checkLucas (p := 20924440085561) (a := 6) (qs := [(2, 3), (5, 1), (11, 1), (61, 1), (1471, 1), (529979, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_92
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_94 : Nat.Prime 28843 := by
  apply prime_of_checkLucas (p := 28843) (a := 2) (qs := [(2, 1), (3, 1), (11, 1), (19, 1), (23, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_95 : Nat.Prime 11909 := by
  apply prime_of_checkLucas (p := 11909) (a := 2) (qs := [(2, 2), (13, 1), (229, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_96 : Nat.Prime 23819 := by
  apply prime_of_checkLucas (p := 23819) (a := 2) (qs := [(2, 1), (11909, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_95
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_97 : Nat.Prime 476381 := by
  apply prime_of_checkLucas (p := 476381) (a := 2) (qs := [(2, 2), (5, 1), (23819, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_96
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_98 : Nat.Prime 500502608147959 := by
  apply prime_of_checkLucas (p := 500502608147959) (a := 3) (qs := [(2, 1), (3, 1), (13, 1), (467, 1), (28843, 1), (476381, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_94
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_97
  cases hx

set_option maxRecDepth 8192 in
private lemma pr_99 : Nat.Prime 20945473673717965747415039999 := by
  apply prime_of_checkLucas (p := 20945473673717965747415039999) (a := 29) (qs := [(2, 1), (20924440085561, 1), (500502608147959, 1)]) (Eq.refl true)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_93
  rcases List.mem_cons.mp hx with rfl | hx; · exact pr_98
  cases hx

private lemma pr_n82 : Nat.Prime 9616119679400945438902492042208761893612639344198400289475059620249599999999 := by
  apply prime_of_checkGauss (p := 9616119679400945438902492042208761893612639344198400289475059620249599999999) (x0 := 9076367023836342888417566344123188847885489720742655516949133083219341802068) (y0 := 4417449365278720873705576108016137295293250865650963796199030342537113146233) (qs := [(2, 35, true, 4808059839700472719451246021104380946806319672099200144737529810124799999999), (3, 17, true, 3205373226466981812967497347402920631204213114732800096491686540083199999999), (5, 8, true, 7079047816487224768684929428500984252502025164595376839070829659421764022902), (7, 7, true, 3744571431392906883778606183824082684937524262911108491789454299618942875867), (11, 3, true, 7113677300800411303983153970707474464158705500267128096397642314410862319457), (13, 3, true, 1871457016170701638006453554631487127792668112508173063987891786987927353629), (17, 3, true, 7499434180924709048172936612274095940131254908816408140796310829622210411496), (19, 2, true, 1499586457080834498619007770244314619607028716798644412625785252030724850601), (23, 2, true, 3589305087686747659215687789896419904843433238132802813299875514615499282210), (29, 2, true, 4683223917378311572225275877533627129195279819531326854758811068734032583338), (31, 1, true, 8210856017920196880174052558492574183613053420825829907408076792657901025727), (37, 1, true, 1946236988197028718257024701249674294621502752902269325822613247561058928139), (41, 1, true, 4778692409448541844130058093087775170628656577029770039407182756820611141971), (43, 1, true, 3025261516794756026706506460464841494840157352763397227645864563236005737059), (47, 1, true, 6171475273946896314455056482413674861282804265029540732542675934990021273672), (53, 1, true, 6078751238723281994541331208560722962840553542268918277463839819629500730122), (59, 1, true, 7501427073421479517836428601005383493717289486821864878197547256749453106734), (83, 1, true, 7133567121665449723322727096332823129938478516327011224359422526345295026991), (89, 1, true, 7050634704162910747818939955961277928152530299700808276875215352814241836396), (97, 1, true, 4149234721066520468641387069923255528802595519882136939688080576494128403753), (101, 1, true, 4960991006486414264599306298508353774458615452814625349758523993202254190281), (103, 1, true, 9040726223625975962211270576834513669715436424011050907045614314949424398645), (107, 1, true, 7381873048203322548234686115526725828842261368802434580627652524733660725288), (109, 1, true, 8963655023076706472006368017202796915891438808336621348234263038033835821872), (113, 1, true, 2228464201366182753688060448126513589432687556644827198633611986287467470628)]) (by decide +kernel)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  rcases List.mem_cons.mp hx with rfl | hx; · exact (prime_of_isPrime97 (by omega) (by rfl))
  cases hx

private lemma wit_1 : Target 1 := mk_wit 1 3 5 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_2 : Target 2 := mk_wit 2 2 5 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_3 : Target 3 := mk_wit 3 1 2 (by omega) rfl Nat.prime_two
private lemma wit_4 : Target 4 := mk_wit 4 1 3 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_5 : Target 5 := mk_wit 5 2 29 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_6 : Target 6 := mk_wit 6 1 5 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_7 : Target 7 := mk_wit 7 3 503 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_8 : Target 8 := mk_wit 8 1 7 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_9 : Target 9 := mk_wit 9 2 89 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_10 : Target 10 := mk_wit 10 2 109 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_11 : Target 11 := mk_wit 11 2 131 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_12 : Target 12 := mk_wit 12 1 11 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_13 : Target 13 := mk_wit 13 2 181 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_14 : Target 14 := mk_wit 14 1 13 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_15 : Target 15 := mk_wit 15 2 239 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_16 : Target 16 := mk_wit 16 2 271 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_17 : Target 17 := mk_wit 17 3 5813 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_18 : Target 18 := mk_wit 18 1 17 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_19 : Target 19 := mk_wit 19 2 379 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_20 : Target 20 := mk_wit 20 1 19 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_21 : Target 21 := mk_wit 21 2 461 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_22 : Target 22 := mk_wit 22 3 12143 (by omega) rfl pr_1
private lemma wit_23 : Target 23 := mk_wit 23 3 13799 (by omega) rfl pr_2
private lemma wit_24 : Target 24 := mk_wit 24 1 23 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_25 : Target 25 := mk_wit 25 17 53916693990528892723199999 (by omega) rfl pr_91
private lemma wit_26 : Target 26 := mk_wit 26 2 701 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_27 : Target 27 := mk_wit 27 4 657719 (by omega) rfl pr_16
private lemma wit_28 : Target 28 := mk_wit 28 2 811 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_29 : Target 29 := mk_wit 29 6 968330879 (by omega) rfl pr_38
private lemma wit_30 : Target 30 := mk_wit 30 1 29 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_31 : Target 31 := mk_wit 31 2 991 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_32 : Target 32 := mk_wit 32 1 31 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_33 : Target 33 := mk_wit 33 10 5339572260422399 (by omega) rfl pr_70
private lemma wit_34 : Target 34 := mk_wit 34 3 42839 (by omega) rfl pr_5
private lemma wit_35 : Target 35 := mk_wit 35 2 1259 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_36 : Target 36 := mk_wit 36 9 257256702743039 (by omega) rfl pr_67
private lemma wit_37 : Target 37 := mk_wit 37 3 54833 (by omega) rfl pr_6
private lemma wit_38 : Target 38 := mk_wit 38 1 37 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_39 : Target 39 := mk_wit 39 2 1559 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_40 : Target 40 := mk_wit 40 3 68879 (by omega) rfl pr_8
private lemma wit_41 : Target 41 := mk_wit 41 2 1721 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_42 : Target 42 := mk_wit 42 1 41 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_43 : Target 43 := mk_wit 43 4 3916439 (by omega) rfl pr_20
private lemma wit_44 : Target 44 := mk_wit 44 1 43 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_45 : Target 45 := mk_wit 45 2 2069 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_46 : Target 46 := mk_wit 46 2 2161 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_47 : Target 47 := mk_wit 47 3 110543 (by omega) rfl pr_9
private lemma wit_48 : Target 48 := mk_wit 48 1 47 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_49 : Target 49 := mk_wit 49 4 6497399 (by omega) rfl pr_23
private lemma wit_50 : Target 50 := mk_wit 50 2 2549 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_51 : Target 51 := mk_wit 51 8 77285267579519 (by omega) rfl pr_62
private lemma wit_52 : Target 52 := mk_wit 52 7 1515397403519 (by omega) rfl pr_48
private lemma wit_53 : Target 53 := mk_wit 53 2 2861 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_54 : Target 54 := mk_wit 54 1 53 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_55 : Target 55 := mk_wit 55 2 3079 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_56 : Target 56 := mk_wit 56 2 3191 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_57 : Target 57 := mk_wit 57 3 195053 (by omega) rfl pr_10
private lemma wit_58 : Target 58 := mk_wit 58 3 205319 (by omega) rfl pr_11
private lemma wit_59 : Target 59 := mk_wit 59 2 3539 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_60 : Target 60 := mk_wit 60 1 59 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_61 : Target 61 := mk_wit 61 11 102208857800726476799 (by omega) rfl pr_80
private lemma wit_62 : Target 62 := mk_wit 62 1 61 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_63 : Target 63 := mk_wit 63 3 262079 (by omega) rfl pr_12
private lemma wit_64 : Target 64 := mk_wit 64 2 4159 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_65 : Target 65 := mk_wit 65 2 4289 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_66 : Target 66 := mk_wit 66 2 4421 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_67 : Target 67 := mk_wit 67 5 1562389079 (by omega) rfl pr_42
private lemma wit_68 : Target 68 := mk_wit 68 1 67 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_69 : Target 69 := mk_wit 69 3 342929 (by omega) rfl pr_14
private lemma wit_70 : Target 70 := mk_wit 70 2 4969 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_71 : Target 71 := mk_wit 71 11 483958036105479935999 (by omega) rfl pr_84
private lemma wit_72 : Target 72 := mk_wit 72 1 71 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_73 : Target 73 := mk_wit 73 4 30791399 (by omega) rfl pr_25
private lemma wit_74 : Target 74 := mk_wit 74 1 73 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_75 : Target 75 := mk_wit 75 3 438899 (by omega) rfl pr_15
private lemma wit_76 : Target 76 := mk_wit 76 2 5851 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_77 : Target 77 := mk_wit 77 7 20925669885119 (by omega) rfl pr_52
private lemma wit_78 : Target 78 := mk_wit 78 7 22828003511039 (by omega) rfl pr_54
private lemma wit_79 : Target 79 := mk_wit 79 5 3484127519 (by omega) rfl pr_45
private lemma wit_80 : Target 80 := mk_wit 80 1 79 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_81 : Target 81 := mk_wit 81 4 46308023 (by omega) rfl pr_28
private lemma wit_82 : Target 82 := mk_wit 82 38 9616119679400945438902492042208761893612639344198400289475059620249599999999 (by omega) rfl pr_n82
private lemma wit_83 : Target 83 := mk_wit 83 2 6971 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_84 : Target 84 := mk_wit 84 1 83 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_85 : Target 85 := mk_wit 85 2 7309 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_86 : Target 86 := mk_wit 86 2 7481 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_87 : Target 87 := mk_wit 87 7 47747057117759 (by omega) rfl pr_57
private lemma wit_88 : Target 88 := mk_wit 88 9 470489622136934399 (by omega) rfl pr_75
private lemma wit_89 : Target 89 := mk_wit 89 2 8009 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_90 : Target 90 := mk_wit 90 1 89 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_91 : Target 91 := mk_wit 91 4 73188023 (by omega) rfl pr_31
private lemma wit_92 : Target 92 := mk_wit 92 4 76405079 (by omega) rfl pr_33
private lemma wit_93 : Target 93 := mk_wit 93 2 8741 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_94 : Target 94 := mk_wit 94 2 8929 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_95 : Target 95 := mk_wit 95 4 86694719 (by omega) rfl pr_35
private lemma wit_96 : Target 96 := mk_wit 96 2 9311 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_97 : Target 97 := mk_wit 97 3 941093 (by omega) rfl pr_18
private lemma wit_98 : Target 98 := mk_wit 98 1 97 (by omega) rfl (prime_of_isPrime97 (by omega) (by rfl))
private lemma wit_99 : Target 99 := mk_wit 99 14 20945473673717965747415039999 (by omega) rfl pr_99
private lemma wit_100 : Target 100 := mk_wit 100 2 10099 (by omega) rfl pr_0

theorem OMA.solution : OMA.R_oeis_a172125_R1.H1 := by
  intro n h1 h2
  change Target n
  rcases Nat.lt_or_ge n 51 with hlt_1_100 | hge_1_100
  ·
    rcases Nat.lt_or_ge n 26 with hlt_1_50 | hge_1_50
    ·
      rcases Nat.lt_or_ge n 13 with hlt_1_25 | hge_1_25
      ·
        rcases Nat.lt_or_ge n 7 with hlt_1_12 | hge_1_12
        ·
          rcases Nat.lt_or_ge n 4 with hlt_1_6 | hge_1_6
          ·
            rcases Nat.lt_or_ge n 2 with hlt_1_3 | hge_1_3
            ·
              have heq : n = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_1_3) h1
              subst heq
              exact wit_1
            ·
              rcases Nat.lt_or_ge n 3 with hlt_2_3 | hge_2_3
              ·
                have heq : n = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_2_3) hge_1_3
                subst heq
                exact wit_2
              ·
                have heq : n = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_1_6) hge_2_3
                subst heq
                exact wit_3
          ·
            rcases Nat.lt_or_ge n 5 with hlt_4_6 | hge_4_6
            ·
              have heq : n = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_4_6) hge_1_6
              subst heq
              exact wit_4
            ·
              rcases Nat.lt_or_ge n 6 with hlt_5_6 | hge_5_6
              ·
                have heq : n = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_5_6) hge_4_6
                subst heq
                exact wit_5
              ·
                have heq : n = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_1_12) hge_5_6
                subst heq
                exact wit_6
        ·
          rcases Nat.lt_or_ge n 10 with hlt_7_12 | hge_7_12
          ·
            rcases Nat.lt_or_ge n 8 with hlt_7_9 | hge_7_9
            ·
              have heq : n = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_7_9) hge_1_12
              subst heq
              exact wit_7
            ·
              rcases Nat.lt_or_ge n 9 with hlt_8_9 | hge_8_9
              ·
                have heq : n = 8 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_8_9) hge_7_9
                subst heq
                exact wit_8
              ·
                have heq : n = 9 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_7_12) hge_8_9
                subst heq
                exact wit_9
          ·
            rcases Nat.lt_or_ge n 11 with hlt_10_12 | hge_10_12
            ·
              have heq : n = 10 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_10_12) hge_7_12
              subst heq
              exact wit_10
            ·
              rcases Nat.lt_or_ge n 12 with hlt_11_12 | hge_11_12
              ·
                have heq : n = 11 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_11_12) hge_10_12
                subst heq
                exact wit_11
              ·
                have heq : n = 12 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_1_25) hge_11_12
                subst heq
                exact wit_12
      ·
        rcases Nat.lt_or_ge n 19 with hlt_13_25 | hge_13_25
        ·
          rcases Nat.lt_or_ge n 16 with hlt_13_18 | hge_13_18
          ·
            rcases Nat.lt_or_ge n 14 with hlt_13_15 | hge_13_15
            ·
              have heq : n = 13 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_13_15) hge_1_25
              subst heq
              exact wit_13
            ·
              rcases Nat.lt_or_ge n 15 with hlt_14_15 | hge_14_15
              ·
                have heq : n = 14 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_14_15) hge_13_15
                subst heq
                exact wit_14
              ·
                have heq : n = 15 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_13_18) hge_14_15
                subst heq
                exact wit_15
          ·
            rcases Nat.lt_or_ge n 17 with hlt_16_18 | hge_16_18
            ·
              have heq : n = 16 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_16_18) hge_13_18
              subst heq
              exact wit_16
            ·
              rcases Nat.lt_or_ge n 18 with hlt_17_18 | hge_17_18
              ·
                have heq : n = 17 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_17_18) hge_16_18
                subst heq
                exact wit_17
              ·
                have heq : n = 18 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_13_25) hge_17_18
                subst heq
                exact wit_18
        ·
          rcases Nat.lt_or_ge n 22 with hlt_19_25 | hge_19_25
          ·
            rcases Nat.lt_or_ge n 20 with hlt_19_21 | hge_19_21
            ·
              have heq : n = 19 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_19_21) hge_13_25
              subst heq
              exact wit_19
            ·
              rcases Nat.lt_or_ge n 21 with hlt_20_21 | hge_20_21
              ·
                have heq : n = 20 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_20_21) hge_19_21
                subst heq
                exact wit_20
              ·
                have heq : n = 21 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_19_25) hge_20_21
                subst heq
                exact wit_21
          ·
            rcases Nat.lt_or_ge n 24 with hlt_22_25 | hge_22_25
            ·
              rcases Nat.lt_or_ge n 23 with hlt_22_23 | hge_22_23
              ·
                have heq : n = 22 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_22_23) hge_19_25
                subst heq
                exact wit_22
              ·
                have heq : n = 23 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_22_25) hge_22_23
                subst heq
                exact wit_23
            ·
              rcases Nat.lt_or_ge n 25 with hlt_24_25 | hge_24_25
              ·
                have heq : n = 24 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_24_25) hge_22_25
                subst heq
                exact wit_24
              ·
                have heq : n = 25 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_1_50) hge_24_25
                subst heq
                exact wit_25
    ·
      rcases Nat.lt_or_ge n 38 with hlt_26_50 | hge_26_50
      ·
        rcases Nat.lt_or_ge n 32 with hlt_26_37 | hge_26_37
        ·
          rcases Nat.lt_or_ge n 29 with hlt_26_31 | hge_26_31
          ·
            rcases Nat.lt_or_ge n 27 with hlt_26_28 | hge_26_28
            ·
              have heq : n = 26 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_26_28) hge_1_50
              subst heq
              exact wit_26
            ·
              rcases Nat.lt_or_ge n 28 with hlt_27_28 | hge_27_28
              ·
                have heq : n = 27 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_27_28) hge_26_28
                subst heq
                exact wit_27
              ·
                have heq : n = 28 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_26_31) hge_27_28
                subst heq
                exact wit_28
          ·
            rcases Nat.lt_or_ge n 30 with hlt_29_31 | hge_29_31
            ·
              have heq : n = 29 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_29_31) hge_26_31
              subst heq
              exact wit_29
            ·
              rcases Nat.lt_or_ge n 31 with hlt_30_31 | hge_30_31
              ·
                have heq : n = 30 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_30_31) hge_29_31
                subst heq
                exact wit_30
              ·
                have heq : n = 31 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_26_37) hge_30_31
                subst heq
                exact wit_31
        ·
          rcases Nat.lt_or_ge n 35 with hlt_32_37 | hge_32_37
          ·
            rcases Nat.lt_or_ge n 33 with hlt_32_34 | hge_32_34
            ·
              have heq : n = 32 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_32_34) hge_26_37
              subst heq
              exact wit_32
            ·
              rcases Nat.lt_or_ge n 34 with hlt_33_34 | hge_33_34
              ·
                have heq : n = 33 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_33_34) hge_32_34
                subst heq
                exact wit_33
              ·
                have heq : n = 34 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_32_37) hge_33_34
                subst heq
                exact wit_34
          ·
            rcases Nat.lt_or_ge n 36 with hlt_35_37 | hge_35_37
            ·
              have heq : n = 35 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_35_37) hge_32_37
              subst heq
              exact wit_35
            ·
              rcases Nat.lt_or_ge n 37 with hlt_36_37 | hge_36_37
              ·
                have heq : n = 36 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_36_37) hge_35_37
                subst heq
                exact wit_36
              ·
                have heq : n = 37 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_26_50) hge_36_37
                subst heq
                exact wit_37
      ·
        rcases Nat.lt_or_ge n 44 with hlt_38_50 | hge_38_50
        ·
          rcases Nat.lt_or_ge n 41 with hlt_38_43 | hge_38_43
          ·
            rcases Nat.lt_or_ge n 39 with hlt_38_40 | hge_38_40
            ·
              have heq : n = 38 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_38_40) hge_26_50
              subst heq
              exact wit_38
            ·
              rcases Nat.lt_or_ge n 40 with hlt_39_40 | hge_39_40
              ·
                have heq : n = 39 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_39_40) hge_38_40
                subst heq
                exact wit_39
              ·
                have heq : n = 40 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_38_43) hge_39_40
                subst heq
                exact wit_40
          ·
            rcases Nat.lt_or_ge n 42 with hlt_41_43 | hge_41_43
            ·
              have heq : n = 41 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_41_43) hge_38_43
              subst heq
              exact wit_41
            ·
              rcases Nat.lt_or_ge n 43 with hlt_42_43 | hge_42_43
              ·
                have heq : n = 42 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_42_43) hge_41_43
                subst heq
                exact wit_42
              ·
                have heq : n = 43 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_38_50) hge_42_43
                subst heq
                exact wit_43
        ·
          rcases Nat.lt_or_ge n 47 with hlt_44_50 | hge_44_50
          ·
            rcases Nat.lt_or_ge n 45 with hlt_44_46 | hge_44_46
            ·
              have heq : n = 44 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_44_46) hge_38_50
              subst heq
              exact wit_44
            ·
              rcases Nat.lt_or_ge n 46 with hlt_45_46 | hge_45_46
              ·
                have heq : n = 45 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_45_46) hge_44_46
                subst heq
                exact wit_45
              ·
                have heq : n = 46 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_44_50) hge_45_46
                subst heq
                exact wit_46
          ·
            rcases Nat.lt_or_ge n 49 with hlt_47_50 | hge_47_50
            ·
              rcases Nat.lt_or_ge n 48 with hlt_47_48 | hge_47_48
              ·
                have heq : n = 47 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_47_48) hge_44_50
                subst heq
                exact wit_47
              ·
                have heq : n = 48 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_47_50) hge_47_48
                subst heq
                exact wit_48
            ·
              rcases Nat.lt_or_ge n 50 with hlt_49_50 | hge_49_50
              ·
                have heq : n = 49 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_49_50) hge_47_50
                subst heq
                exact wit_49
              ·
                have heq : n = 50 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_1_100) hge_49_50
                subst heq
                exact wit_50
  ·
    rcases Nat.lt_or_ge n 76 with hlt_51_100 | hge_51_100
    ·
      rcases Nat.lt_or_ge n 63 with hlt_51_75 | hge_51_75
      ·
        rcases Nat.lt_or_ge n 57 with hlt_51_62 | hge_51_62
        ·
          rcases Nat.lt_or_ge n 54 with hlt_51_56 | hge_51_56
          ·
            rcases Nat.lt_or_ge n 52 with hlt_51_53 | hge_51_53
            ·
              have heq : n = 51 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_51_53) hge_1_100
              subst heq
              exact wit_51
            ·
              rcases Nat.lt_or_ge n 53 with hlt_52_53 | hge_52_53
              ·
                have heq : n = 52 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_52_53) hge_51_53
                subst heq
                exact wit_52
              ·
                have heq : n = 53 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_51_56) hge_52_53
                subst heq
                exact wit_53
          ·
            rcases Nat.lt_or_ge n 55 with hlt_54_56 | hge_54_56
            ·
              have heq : n = 54 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_54_56) hge_51_56
              subst heq
              exact wit_54
            ·
              rcases Nat.lt_or_ge n 56 with hlt_55_56 | hge_55_56
              ·
                have heq : n = 55 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_55_56) hge_54_56
                subst heq
                exact wit_55
              ·
                have heq : n = 56 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_51_62) hge_55_56
                subst heq
                exact wit_56
        ·
          rcases Nat.lt_or_ge n 60 with hlt_57_62 | hge_57_62
          ·
            rcases Nat.lt_or_ge n 58 with hlt_57_59 | hge_57_59
            ·
              have heq : n = 57 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_57_59) hge_51_62
              subst heq
              exact wit_57
            ·
              rcases Nat.lt_or_ge n 59 with hlt_58_59 | hge_58_59
              ·
                have heq : n = 58 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_58_59) hge_57_59
                subst heq
                exact wit_58
              ·
                have heq : n = 59 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_57_62) hge_58_59
                subst heq
                exact wit_59
          ·
            rcases Nat.lt_or_ge n 61 with hlt_60_62 | hge_60_62
            ·
              have heq : n = 60 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_60_62) hge_57_62
              subst heq
              exact wit_60
            ·
              rcases Nat.lt_or_ge n 62 with hlt_61_62 | hge_61_62
              ·
                have heq : n = 61 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_61_62) hge_60_62
                subst heq
                exact wit_61
              ·
                have heq : n = 62 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_51_75) hge_61_62
                subst heq
                exact wit_62
      ·
        rcases Nat.lt_or_ge n 69 with hlt_63_75 | hge_63_75
        ·
          rcases Nat.lt_or_ge n 66 with hlt_63_68 | hge_63_68
          ·
            rcases Nat.lt_or_ge n 64 with hlt_63_65 | hge_63_65
            ·
              have heq : n = 63 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_63_65) hge_51_75
              subst heq
              exact wit_63
            ·
              rcases Nat.lt_or_ge n 65 with hlt_64_65 | hge_64_65
              ·
                have heq : n = 64 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_64_65) hge_63_65
                subst heq
                exact wit_64
              ·
                have heq : n = 65 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_63_68) hge_64_65
                subst heq
                exact wit_65
          ·
            rcases Nat.lt_or_ge n 67 with hlt_66_68 | hge_66_68
            ·
              have heq : n = 66 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_66_68) hge_63_68
              subst heq
              exact wit_66
            ·
              rcases Nat.lt_or_ge n 68 with hlt_67_68 | hge_67_68
              ·
                have heq : n = 67 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_67_68) hge_66_68
                subst heq
                exact wit_67
              ·
                have heq : n = 68 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_63_75) hge_67_68
                subst heq
                exact wit_68
        ·
          rcases Nat.lt_or_ge n 72 with hlt_69_75 | hge_69_75
          ·
            rcases Nat.lt_or_ge n 70 with hlt_69_71 | hge_69_71
            ·
              have heq : n = 69 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_69_71) hge_63_75
              subst heq
              exact wit_69
            ·
              rcases Nat.lt_or_ge n 71 with hlt_70_71 | hge_70_71
              ·
                have heq : n = 70 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_70_71) hge_69_71
                subst heq
                exact wit_70
              ·
                have heq : n = 71 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_69_75) hge_70_71
                subst heq
                exact wit_71
          ·
            rcases Nat.lt_or_ge n 74 with hlt_72_75 | hge_72_75
            ·
              rcases Nat.lt_or_ge n 73 with hlt_72_73 | hge_72_73
              ·
                have heq : n = 72 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_72_73) hge_69_75
                subst heq
                exact wit_72
              ·
                have heq : n = 73 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_72_75) hge_72_73
                subst heq
                exact wit_73
            ·
              rcases Nat.lt_or_ge n 75 with hlt_74_75 | hge_74_75
              ·
                have heq : n = 74 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_74_75) hge_72_75
                subst heq
                exact wit_74
              ·
                have heq : n = 75 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_51_100) hge_74_75
                subst heq
                exact wit_75
    ·
      rcases Nat.lt_or_ge n 88 with hlt_76_100 | hge_76_100
      ·
        rcases Nat.lt_or_ge n 82 with hlt_76_87 | hge_76_87
        ·
          rcases Nat.lt_or_ge n 79 with hlt_76_81 | hge_76_81
          ·
            rcases Nat.lt_or_ge n 77 with hlt_76_78 | hge_76_78
            ·
              have heq : n = 76 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_76_78) hge_51_100
              subst heq
              exact wit_76
            ·
              rcases Nat.lt_or_ge n 78 with hlt_77_78 | hge_77_78
              ·
                have heq : n = 77 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_77_78) hge_76_78
                subst heq
                exact wit_77
              ·
                have heq : n = 78 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_76_81) hge_77_78
                subst heq
                exact wit_78
          ·
            rcases Nat.lt_or_ge n 80 with hlt_79_81 | hge_79_81
            ·
              have heq : n = 79 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_79_81) hge_76_81
              subst heq
              exact wit_79
            ·
              rcases Nat.lt_or_ge n 81 with hlt_80_81 | hge_80_81
              ·
                have heq : n = 80 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_80_81) hge_79_81
                subst heq
                exact wit_80
              ·
                have heq : n = 81 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_76_87) hge_80_81
                subst heq
                exact wit_81
        ·
          rcases Nat.lt_or_ge n 85 with hlt_82_87 | hge_82_87
          ·
            rcases Nat.lt_or_ge n 83 with hlt_82_84 | hge_82_84
            ·
              have heq : n = 82 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_82_84) hge_76_87
              subst heq
              exact wit_82
            ·
              rcases Nat.lt_or_ge n 84 with hlt_83_84 | hge_83_84
              ·
                have heq : n = 83 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_83_84) hge_82_84
                subst heq
                exact wit_83
              ·
                have heq : n = 84 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_82_87) hge_83_84
                subst heq
                exact wit_84
          ·
            rcases Nat.lt_or_ge n 86 with hlt_85_87 | hge_85_87
            ·
              have heq : n = 85 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_85_87) hge_82_87
              subst heq
              exact wit_85
            ·
              rcases Nat.lt_or_ge n 87 with hlt_86_87 | hge_86_87
              ·
                have heq : n = 86 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_86_87) hge_85_87
                subst heq
                exact wit_86
              ·
                have heq : n = 87 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_76_100) hge_86_87
                subst heq
                exact wit_87
      ·
        rcases Nat.lt_or_ge n 94 with hlt_88_100 | hge_88_100
        ·
          rcases Nat.lt_or_ge n 91 with hlt_88_93 | hge_88_93
          ·
            rcases Nat.lt_or_ge n 89 with hlt_88_90 | hge_88_90
            ·
              have heq : n = 88 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_88_90) hge_76_100
              subst heq
              exact wit_88
            ·
              rcases Nat.lt_or_ge n 90 with hlt_89_90 | hge_89_90
              ·
                have heq : n = 89 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_89_90) hge_88_90
                subst heq
                exact wit_89
              ·
                have heq : n = 90 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_88_93) hge_89_90
                subst heq
                exact wit_90
          ·
            rcases Nat.lt_or_ge n 92 with hlt_91_93 | hge_91_93
            ·
              have heq : n = 91 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_91_93) hge_88_93
              subst heq
              exact wit_91
            ·
              rcases Nat.lt_or_ge n 93 with hlt_92_93 | hge_92_93
              ·
                have heq : n = 92 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_92_93) hge_91_93
                subst heq
                exact wit_92
              ·
                have heq : n = 93 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_88_100) hge_92_93
                subst heq
                exact wit_93
        ·
          rcases Nat.lt_or_ge n 97 with hlt_94_100 | hge_94_100
          ·
            rcases Nat.lt_or_ge n 95 with hlt_94_96 | hge_94_96
            ·
              have heq : n = 94 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_94_96) hge_88_100
              subst heq
              exact wit_94
            ·
              rcases Nat.lt_or_ge n 96 with hlt_95_96 | hge_95_96
              ·
                have heq : n = 95 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_95_96) hge_94_96
                subst heq
                exact wit_95
              ·
                have heq : n = 96 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_94_100) hge_95_96
                subst heq
                exact wit_96
          ·
            rcases Nat.lt_or_ge n 99 with hlt_97_100 | hge_97_100
            ·
              rcases Nat.lt_or_ge n 98 with hlt_97_98 | hge_97_98
              ·
                have heq : n = 97 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_97_98) hge_94_100
                subst heq
                exact wit_97
              ·
                have heq : n = 98 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_97_100) hge_97_98
                subst heq
                exact wit_98
            ·
              rcases Nat.lt_or_ge n 100 with hlt_99_100 | hge_99_100
              ·
                have heq : n = 99 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_99_100) hge_97_100
                subst heq
                exact wit_99
              ·
                have heq : n = 100 := Nat.le_antisymm h2 hge_99_100
                subst heq
                exact wit_100
