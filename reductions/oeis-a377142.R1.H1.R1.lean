import OMAReductions.R_oeis_a377142_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction

-- Credit: @The-Little-Bee
namespace OMA.R_oeis_a377142_R1_H1_R1

open OMA.S_oeis_a377142

/-- The totient equation forces the odd neighbour of twice a term to be
a power of a prime congruent to three modulo four. -/
def H1 : Prop :=
  ∀ m : ℕ, T m → ∃ r e : ℕ, r.Prime ∧ r % 4 = 3 ∧ 0 < e ∧ 2 * m - 1 = r ^ e

/-- The remaining exponents satisfy the order bound modulo the even neighbour.
For odd exponents the prime base is Mersenne and three cannot divide the exponent. -/
def H2 : Prop :=
  ∀ m r e : ℕ, r.Prime → r % 4 = 3 → 4 ≤ e → 2 * m - 1 = r ^ e →
    r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 * m → r < p) →
    4 * e ∣ r ^ (e - 1) * (r - 1) + 2 →
    (Odd e → (∃ a : ℕ, a.Prime ∧ r + 1 = 2 ^ a) ∧ ¬ 3 ∣ e) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p ^ (q - 1)

/-- When the neighbour is prime, the odd part of m must be one. -/
theorem prime_neighbour {m : ℕ} (hm : T m) (hp : (2 * m - 1).Prime) :
    ∃ q : ℕ, q.Prime ∧ m = 2 ^ (q - 1) := by
  obtain ⟨hmpos, heq⟩ := hm
  rw [Nat.totient_prime hp] at heq
  have hphi : (2 * m).totient = m := by omega
  obtain ⟨k, b, hodd, hmb⟩ := Nat.exists_eq_two_pow_mul_odd hmpos.ne'
  have hcop : (2 ^ (k + 1)).Coprime b :=
    (Nat.coprime_two_left.mpr hodd).pow_left _
  have hdouble : 2 * m = 2 ^ (k + 1) * b := by rw [hmb, pow_succ', mul_assoc]
  rw [hdouble, Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two,
    hmb] at hphi
  have hbphi : b.totient = b := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) k)
    simpa using hphi
  have hb : b = 1 := by
    have hbpos : 0 < b := by obtain ⟨u, hu⟩ := hodd; omega
    by_contra h
    exact (Nat.totient_lt b (by omega)).ne hbphi
  have hm2 : m = 2 ^ k := by simpa [hb] using hmb
  have hmersenne : (2 ^ (k + 1) - 1).Prime := by
    simpa only [hm2, pow_succ'] using hp
  have hnotone : k + 1 ≠ 1 := by
    rintro h
    rw [h] at hmersenne
    exact Nat.not_prime_one (by simpa only [pow_one] using hmersenne)
  exact ⟨k + 1, (Nat.prime_of_pow_sub_one_prime hnotone hmersenne).2, by simpa using hm2⟩

/-- The divisors of a proper divisor b already account for b in the sum of
the totients of the divisors of m. The term at m is additional. -/
private theorem totient_add_divisor_le {m b : ℕ} (hm : 0 < m) (hd : b ∣ m) (hlt : b < m) :
    m.totient + b ≤ m := by
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hd hm
  have hnot : m ∉ b.divisors := fun h =>
    hlt.not_ge (Nat.le_of_dvd hbpos (Nat.dvd_of_mem_divisors h))
  have sub : insert m b.divisors ⊆ m.divisors := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hib
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hib).trans hd, hm.ne'⟩
  have bound : (insert m b.divisors).sum Nat.totient ≤ m.divisors.sum Nat.totient :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  simpa only [Finset.sum_insert hnot, Nat.sum_totient] using bound

/-- A square neighbour forces m to be prime: otherwise its largest proper
divisor would already exceed the whole deficit m - φ(m). -/
theorem square_neighbour {m r : ℕ} (hm : T m) (hr : r.Prime) (hmod : r % 4 = 3)
    (hsquare : 2 * m - 1 = r ^ 2) : m = 5 := by
  obtain ⟨hmpos, heq⟩ := hm
  have doubled : 2 * m = r ^ 2 + 1 := by omega
  have modd : Odd m := by
    obtain ⟨u, hru⟩ : ∃ u : ℕ, r = 4 * u + 3 := ⟨r / 4, by omega⟩
    rw [hru] at doubled
    exact ⟨4 * u ^ 2 + 6 * u + 2, by nlinarith⟩
  rw [hsquare, Nat.totient_prime_pow_succ hr 1, pow_one, Nat.totient_two_mul_of_odd modd] at heq
  have rid : r * (r - 1) + r = r ^ 2 := by
    calc
      r * (r - 1) + r = r * ((r - 1) + 1) := by ring
      _ = r ^ 2 := by rw [Nat.sub_add_cancel hr.one_le, pow_two]
  have deficit : 2 * m + 1 = 2 * m.totient + r := by omega
  have hm2 : 1 < m := by nlinarith [Nat.pow_le_pow_left (by omega : 3 ≤ r) 2]
  have mprime : m.Prime := by
    by_contra h
    let a := m.minFac
    let b := m / a
    have ha : 1 < a := (Nat.minFac_prime hm2.ne').one_lt
    have hab : a * b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hbd : b ∣ m := ⟨a, hab.symm.trans (Nat.mul_comm a b)⟩
    have hblt : b < m := Nat.div_lt_self hmpos ha
    have hbound := totient_add_divisor_le hmpos hbd hblt
    have hsmall : 2 * b < r := by omega
    have habLe : a ≤ b := by
      have hs : a * a ≤ a * b := by
        calc
          a * a = a ^ 2 := (pow_two a).symm
          _ ≤ m := Nat.minFac_sq_le_self hmpos h
          _ = a * b := hab.symm
      exact Nat.le_of_mul_le_mul_left hs (by omega)
    have mLe : m ≤ b ^ 2 := by
      calc
        m = a * b := hab.symm
        _ ≤ b * b := Nat.mul_le_mul_right b habLe
        _ = b ^ 2 := (pow_two b).symm
    nlinarith [Nat.pow_le_pow_left hsmall.le 2]
  rw [Nat.totient_prime mprime] at deficit
  have : r = 3 := by omega
  subst r
  norm_num at doubled
  omega

private theorem totient_mult_bound (k n : ℕ) : (k * n).totient ≤ k * n.totient := by
  induction k using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc]
    by_cases hd : p ∣ a * n
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      exact Nat.mul_le_mul_left _ ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

/-- An odd prime factor of twice a candidate exceeds the base of its
    neighbouring prime power. -/
theorem odd_factor_gt_base {m r e p : ℕ} (hr : r.Prime) (he : 0 < e)
    (hm : 2 * m = r ^ e + 1)
    (hφ : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 * m) : r < p := by
  have hpm : p ∣ m := (hp.dvd_mul.mp hd).resolve_left
    (fun h => hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))
  obtain ⟨k, hk⟩ := hpm
  have hn : 2 * m = k * (2 * p) := by rw [hk]; ac_rfl
  have hbound := totient_mult_bound k (2 * p)
  rw [← hn, Nat.totient_two_mul_of_odd (hp.odd_of_ne_two hp2), Nat.totient_prime hp] at hbound
  set u := r ^ (e - 1) with hu
  have hpow : r ^ e = u * r := by
    rw [hu, ← pow_succ, Nat.sub_add_cancel he]
  rw [hpow] at hm
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr.one_le
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hur : u * (r - 1) + u = u * r := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hr1]
  have hkp : k * (p - 1) + k = k * p := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hp1]
  have hm' : m = k * p := hk.trans (Nat.mul_comm p k)
  have hdef : 2 * k < u := by omega
  by_contra! hle
  have hlow := Nat.mul_le_mul_left (2 * k) hle
  have hhigh := Nat.mul_le_mul_right r hdef.le
  nlinarith

/-- Multiplication by r modulo r^e+1 has exact order 2e. -/
theorem twice_exp_dvd_totient {r e : ℕ} (hr : 1 < r) (he : 0 < e) :
    2 * e ∣ (r ^ e + 1).totient := by
  let n := r ^ e + 1
  let x : ZMod n := r
  have hn : 1 < n := by dsimp [n]; have := pow_pos (by omega : 0 < r) e; omega
  have : NeZero n := ⟨by omega⟩
  have hx : x ^ e = -1 := by
    apply eq_neg_of_add_eq_zero_left
    change (r : ZMod n) ^ e + 1 = 0
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add]
    exact ZMod.natCast_self n
  have hperiod : orderOf x ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hx]
    simp
  have hpos := Nat.pos_of_dvd_of_pos hperiod (by omega)
  have hexact : orderOf x = 2 * e := by
    by_contra h
    obtain ⟨k, hk⟩ := hperiod
    have hk2 : 2 ≤ k := by
      rcases k with _ | k
      · simp at hk; omega
      · rcases k with _ | k
        · simp at hk; omega
        · omega
    have hhalf : orderOf x ≤ e := by
      have := Nat.mul_le_mul_left (orderOf x) hk2
      omega
    have hlt : r ^ orderOf x < n :=
      Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) hhalf)
    have heq : r ^ orderOf x ≡ 1 [MOD n] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_one, x] using pow_orderOf_eq_one x
    change r ^ orderOf x % n = 1 % n at heq
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hn] at heq
    exact (Nat.one_lt_pow (by omega) hr).ne' heq
  have hc : r.Coprime n := (Nat.coprime_pow_left_iff he _ _).mp (by
    dsimp [n]
    simp)
  let u := ZMod.unitOfCoprime r hc
  have hu : u ^ n.totient = 1 := by
    rw [← ZMod.card_units_eq_totient n]
    exact pow_card_eq_one
  rw [← hexact]
  apply orderOf_dvd_of_pow_eq_one
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, ZMod.coe_unitOfCoprime, x]
    using congrArg (fun a : (ZMod n)ˣ => (a : ZMod n)) hu

theorem mersenne_of_odd_exponent (r e : ℕ) (hr : r.Prime) (hmod : r % 4 = 3)
    (he : Odd e) (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ r ^ e + 1 → r < p) :
    ∃ a : ℕ, a.Prime ∧ r + 1 = 2 ^ a := by
  have hd : r + 1 ∣ r ^ e + 1 := by
    simpa only [one_pow] using he.nat_add_dvd_pow_add_pow r 1
  have hpowers := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2)
    (Nat.succ_ne_zero r) (by
      intro p hp hpd
      by_contra hne
      have hbig := large p hp hne (hpd.trans hd)
      have hsmall := Nat.le_of_dvd (Nat.succ_pos r) hpd
      have hodd := hp.eq_two_or_odd.resolve_left hne
      omega)
  let a := (r + 1).primeFactorsList.length
  change r + 1 = 2 ^ a at hpowers
  have ha : a ≠ 1 := by
    intro hh
    rw [hh, pow_one] at hpowers
    omega
  have hr' : 2 ^ a - 1 = r := by omega
  exact ⟨a, (Nat.prime_of_pow_sub_one_prime ha (hr' ▸ hr)).2, hpowers⟩

theorem three_not_dvd_exponent (r e : ℕ) (he : 2 ≤ e)
    (hmers : ∃ a : ℕ, a.Prime ∧ r + 1 = 2 ^ a)
    (hd : 4 * e ∣ r ^ (e - 1) * (r - 1) + 2) : ¬ 3 ∣ e := by
  intro hthree
  have htot := hthree.trans ((dvd_mul_left e 4).trans hd)
  obtain ⟨a, ha, hpow⟩ := hmers
  rcases ha.eq_two_or_odd' with rfl | ⟨k, hk⟩
  · have hr3 : r = 3 := by change r + 1 = 4 at hpow; omega
    subst r
    have hdiv : 3 ∣ 3 ^ (e - 1) := dvd_pow_self _ (by omega)
    have hdiv' := dvd_mul_of_dvd_left hdiv (3 - 1)
    have := (Nat.dvd_add_right hdiv').mp htot
    omega
  · have hm : 2 ^ a ≡ 2 [MOD 3] := by
      rw [hk, pow_add, pow_mul, pow_one]
      have hfour : 2 ^ 2 ≡ 1 [MOD 3] := by decide
      simpa only [one_pow, one_mul] using (hfour.pow k).mul_right 2
    change 2 ^ a % 3 = 2 at hm
    have hr1 : (r - 1) % 3 = 0 := by omega
    have hdiv' := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hr1) (r ^ (e - 1))
    have := (Nat.dvd_add_right hdiv').mp htot
    omega

theorem main : H1 → H2 → OMA.R_oeis_a377142_R1.H1 := by
  intro structureBound proper m hm
  obtain ⟨r, e, hr, hmod, he, hn⟩ := structureBound m hm
  by_cases h : e = 1
  · have hnprime : (2 * m - 1).Prime := by simpa [hn, h] using hr
    obtain ⟨q, hq, hm2⟩ := prime_neighbour hm hnprime
    exact ⟨2, q, Nat.prime_two, hq, hm2⟩
  · by_cases hs : e = 2
    · have hm5 := square_neighbour hm hr hmod (by simpa [hs] using hn)
      exact ⟨5, 2, by decide, by decide, by simpa using hm5⟩
    · have hpos := hm.1
      have doubled : 2 * m = r ^ e + 1 := by omega
      have eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient := by
        rw [← Nat.totient_prime_pow hr he, ← hn]
        exact hm.2
      have large (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 * m) : r < p :=
        odd_factor_gt_base hr he doubled eqn hp hp2 hd
      have orderBound := twice_exp_dvd_totient hr.one_lt he
      rw [← doubled] at orderBound
      have four : 4 * e ∣ r ^ (e - 1) * (r - 1) + 2 := by
        rw [eqn]
        simpa [← mul_assoc] using Nat.mul_dvd_mul_left 2 orderBound
      have hodd (oddExp : Odd e) : (∃ a : ℕ, a.Prime ∧ r + 1 = 2 ^ a) ∧ ¬ 3 ∣ e := by
        have hmrs := mersenne_of_odd_exponent r e hr hmod oddExp (by rwa [← doubled])
        exact ⟨hmrs, three_not_dvd_exponent r e (by omega) hmrs four⟩
      have hc : e ≠ 3 := by
        rintro rfl
        exact (hodd (by decide)).2 dvd_rfl
      exact proper m r e hr hmod (by omega) hn eqn large four hodd

end OMA.R_oeis_a377142_R1_H1_R1
