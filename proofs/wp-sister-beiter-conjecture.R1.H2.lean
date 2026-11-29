import OMAReductions.R_wp_sister_beiter_conjecture_R1

-- Step wp-sister-beiter-conjecture.R1.H2
-- Credit: @xor2k

open Polynomial BigOperators

namespace SisterBeiterP7

private lemma geom_sum_mul_X_pow_sub_one (k d : ℕ) :
    (∑ a ∈ Finset.range k, (X : ℤ[X]) ^ (a * d)) * (X ^ d - 1) = X ^ (k * d) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hmul : (X : ℤ[X]) ^ (k * d) * (X ^ d - 1) = X ^ ((k + 1) * d) - X ^ (k * d) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.succ_mul]
    rw [hmul]
    ring

private lemma exists_bezout_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ s t : ℕ, 1 ≤ s ∧ s < q ∧ 1 ≤ t ∧ t < p ∧ s * p + t * q = p * q + 1 := by
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  letI : NeZero q := ⟨hq.ne_zero⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let s : ℕ := ((p : ZMod q)⁻¹).val
  let t : ℕ := ((q : ZMod p)⁻¹).val
  have hs_lt : s < q := ZMod.val_lt _
  have ht_lt : t < p := ZMod.val_lt _
  have hp_u : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  have hq_u : IsUnit (q : ZMod p) := (ZMod.isUnit_iff_coprime q p).mpr hcop.symm
  have hsp : (s * p : ZMod q) = 1 := by
    change (((p : ZMod q)⁻¹).val : ZMod q) * (p : ZMod q) = 1
    rw [ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit _ hp_u]
  have htq : (t * q : ZMod p) = 1 := by
    change (((q : ZMod p)⁻¹).val : ZMod p) * (q : ZMod p) = 1
    rw [ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit _ hq_u]
  have hs1 : 1 ≤ s := by
    by_contra h
    have hs0 : s = 0 := by omega
    rw [hs0, Nat.cast_zero, zero_mul] at hsp
    haveI : Fact q.Prime := ⟨hq⟩
    exact zero_ne_one hsp
  have ht1 : 1 ≤ t := by
    by_contra h
    have ht0 : t = 0 := by omega
    rw [ht0, Nat.cast_zero, zero_mul] at htq
    haveI : Fact p.Prime := ⟨hp⟩
    exact zero_ne_one htq
  have hdq : q ∣ s * p + t * q - 1 := by
    have h1 : ((s * p + t * q : ℕ) : ZMod q) = (1 : ZMod q) := by
      push_cast; simp [hsp]
    have h2 : ((s * p + t * q - 1 : ℕ) : ZMod q) = 0 := by
      have hge : 1 ≤ s * p + t * q := by nlinarith [hp.two_le, hq.two_le]
      rw [Nat.cast_sub hge, h1, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h2
  have hdp : p ∣ s * p + t * q - 1 := by
    have h1 : ((s * p + t * q : ℕ) : ZMod p) = (1 : ZMod p) := by
      push_cast; simp [htq]
    have h2 : ((s * p + t * q - 1 : ℕ) : ZMod p) = 0 := by
      have hge : 1 ≤ s * p + t * q := by nlinarith [hp.two_le, hq.two_le]
      rw [Nat.cast_sub hge, h1, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h2
  have hdpq : p * q ∣ s * p + t * q - 1 := hcop.mul_dvd_of_dvd_of_dvd hdp hdq
  rcases hdpq with ⟨k, hk⟩
  have hge : 2 ≤ s * p + t * q := by nlinarith [hp.two_le, hq.two_le]
  have hlt1 : 0 < s * p + t * q - 1 := by omega
  have hle2 : s * p + t * q ≤ 2 * (p * q) := by nlinarith [hp.two_le, hq.two_le]
  have hlt2 : s * p + t * q - 1 < 2 * (p * q) := by omega
  have hk1 : k = 1 := by
    have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
    have hk2 : k < 2 := by nlinarith [hp.pos, hq.pos]
    omega
  refine ⟨s, t, hs1, hs_lt, ht1, ht_lt, ?_⟩
  rw [hk1, mul_one] at hk
  omega

private lemma X_pow_sub_one_ne_zero {d : ℕ} (hd : 0 < d) : ((X : ℤ[X]) ^ d - 1) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : ℤ[X] => f.coeff d) h
  simp [coeff_sub, coeff_X_pow, coeff_one, hd.ne'] at hc

private lemma cyclotomic_pq_mul_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    cyclotomic (p * q) ℤ * ((X ^ p - 1) * (X ^ q - 1)) = (X ^ (p * q) - 1) * (X - 1) := by
  have hnotdvd : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have h1 : cyclotomic p ℤ * (X - 1) = X ^ p - 1 := cyclotomic_prime_mul_X_sub_one ℤ p
  have h2 : expand ℤ q (cyclotomic p ℤ) = cyclotomic (p * q) ℤ * cyclotomic p ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hq hnotdvd ℤ
  have h3 : expand ℤ q (X ^ p - 1) = X ^ (p * q) - 1 := by
    simp [map_sub, map_pow, expand_X, ← pow_mul, mul_comm]
  have h4 : expand ℤ q (cyclotomic p ℤ * (X - 1)) =
      (cyclotomic (p * q) ℤ * cyclotomic p ℤ) * (X ^ q - 1) := by
    rw [map_mul, h2, map_sub, expand_X, map_one]
  rw [h1, h3] at h4
  calc
    cyclotomic (p * q) ℤ * ((X ^ p - 1) * (X ^ q - 1))
        = cyclotomic (p * q) ℤ * ((cyclotomic p ℤ * (X - 1)) * (X ^ q - 1)) := by rw [h1]
    _ = ((cyclotomic (p * q) ℤ * cyclotomic p ℤ) * (X ^ q - 1)) * (X - 1) := by ring
    _ = (X ^ (p * q) - 1) * (X - 1) := by rw [← h4]

private lemma cyclotomic_pq_eq_explicit {p q s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hs1 : 1 ≤ s) (hsq : s < q) (ht1 : 1 ≤ t) (htp : t < p) (hst : s * p + t * q = p * q + 1) :
    cyclotomic (p * q) ℤ =
      (∑ a ∈ Finset.range s, ∑ b ∈ Finset.range t, (X : ℤ[X]) ^ (a * p + b * q)) -
      (∑ a ∈ Finset.range (q - s), ∑ b ∈ Finset.range (p - t), (X : ℤ[X]) ^ (a * p + b * q + 1)) := by
  have hne : ((X : ℤ[X]) ^ p - 1) * (X ^ q - 1) ≠ 0 :=
    mul_ne_zero (X_pow_sub_one_ne_zero hp.pos) (X_pow_sub_one_ne_zero hq.pos)
  apply mul_right_cancel₀ hne
  rw [cyclotomic_pq_mul_eq hp hq hpq]
  have hS1 : (∑ a ∈ Finset.range s, ∑ b ∈ Finset.range t, (X : ℤ[X]) ^ (a * p + b * q)) =
      (∑ a ∈ Finset.range s, (X : ℤ[X]) ^ (a * p)) * (∑ b ∈ Finset.range t, (X : ℤ[X]) ^ (b * q)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pow_add]
  have hS2 : (∑ a ∈ Finset.range (q - s), ∑ b ∈ Finset.range (p - t), (X : ℤ[X]) ^ (a * p + b * q + 1)) =
      X * ((∑ a ∈ Finset.range (q - s), (X : ℤ[X]) ^ (a * p)) *
           (∑ b ∈ Finset.range (p - t), (X : ℤ[X]) ^ (b * q))) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pow_succ, pow_add]; ring
  rw [hS1, hS2]
  have hM1 : ((∑ a ∈ Finset.range s, (X : ℤ[X]) ^ (a * p)) *
      (∑ b ∈ Finset.range t, (X : ℤ[X]) ^ (b * q))) * ((X ^ p - 1) * (X ^ q - 1)) =
      (X ^ (s * p) - 1) * (X ^ (t * q) - 1) := by
    calc
      ((∑ a ∈ Finset.range s, (X : ℤ[X]) ^ (a * p)) *
          (∑ b ∈ Finset.range t, (X : ℤ[X]) ^ (b * q))) * ((X ^ p - 1) * (X ^ q - 1))
          = ((∑ a ∈ Finset.range s, (X : ℤ[X]) ^ (a * p)) * (X ^ p - 1)) *
            ((∑ b ∈ Finset.range t, (X : ℤ[X]) ^ (b * q)) * (X ^ q - 1)) := by ring
      _ = (X ^ (s * p) - 1) * (X ^ (t * q) - 1) := by
            rw [geom_sum_mul_X_pow_sub_one, geom_sum_mul_X_pow_sub_one]
  have hM2 : (X * ((∑ a ∈ Finset.range (q - s), (X : ℤ[X]) ^ (a * p)) *
      (∑ b ∈ Finset.range (p - t), (X : ℤ[X]) ^ (b * q)))) * ((X ^ p - 1) * (X ^ q - 1)) =
      X * ((X ^ ((q - s) * p) - 1) * (X ^ ((p - t) * q) - 1)) := by
    calc
      (X * ((∑ a ∈ Finset.range (q - s), (X : ℤ[X]) ^ (a * p)) *
          (∑ b ∈ Finset.range (p - t), (X : ℤ[X]) ^ (b * q)))) * ((X ^ p - 1) * (X ^ q - 1))
          = X * (((∑ a ∈ Finset.range (q - s), (X : ℤ[X]) ^ (a * p)) * (X ^ p - 1)) *
                 ((∑ b ∈ Finset.range (p - t), (X : ℤ[X]) ^ (b * q)) * (X ^ q - 1))) := by ring
      _ = X * ((X ^ ((q - s) * p) - 1) * (X ^ ((p - t) * q) - 1)) := by
            rw [geom_sum_mul_X_pow_sub_one, geom_sum_mul_X_pow_sub_one]
  rw [show (((∑ a ∈ Finset.range s, (X : ℤ[X]) ^ (a * p)) *
        (∑ b ∈ Finset.range t, (X : ℤ[X]) ^ (b * q))) -
      X * ((∑ a ∈ Finset.range (q - s), (X : ℤ[X]) ^ (a * p)) *
        (∑ b ∈ Finset.range (p - t), (X : ℤ[X]) ^ (b * q)))) * ((X ^ p - 1) * (X ^ q - 1)) =
      ((∑ a ∈ Finset.range s, (X : ℤ[X]) ^ (a * p)) *
        (∑ b ∈ Finset.range t, (X : ℤ[X]) ^ (b * q))) * ((X ^ p - 1) * (X ^ q - 1)) -
      (X * ((∑ a ∈ Finset.range (q - s), (X : ℤ[X]) ^ (a * p)) *
        (∑ b ∈ Finset.range (p - t), (X : ℤ[X]) ^ (b * q)))) * ((X ^ p - 1) * (X ^ q - 1)) from
      sub_mul _ _ _]
  rw [hM1, hM2]
  have he1 : (q - s) * p + 1 = t * q := by
    have : (q - s) * p + s * p = q * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hsq.le]
    nlinarith
  have he2 : (p - t) * q + 1 = s * p := by
    have : (p - t) * q + t * q = p * q := by rw [← Nat.add_mul, Nat.sub_add_cancel htp.le]
    nlinarith
  have he3 : (q - s) * p + (p - t) * q + 1 = p * q := by nlinarith
  have hpow1 : (X : ℤ[X]) ^ (s * p) * X ^ (t * q) = X ^ (p * q) * X := by
    rw [← pow_add, hst, pow_succ]
  have hpow2 : (X : ℤ[X]) * (X ^ ((q - s) * p) * X ^ ((p - t) * q)) = X ^ (p * q) := by
    rw [← pow_add, mul_comm, ← pow_succ, he3]
  have hpow3 : (X : ℤ[X]) * X ^ ((q - s) * p) = X ^ (t * q) := by
    rw [mul_comm, ← pow_succ, he1]
  have hpow4 : (X : ℤ[X]) * X ^ ((p - t) * q) = X ^ (s * p) := by
    rw [mul_comm, ← pow_succ, he2]
  calc
    ((X : ℤ[X]) ^ (p * q) - 1) * (X - 1)
        = (X : ℤ[X]) ^ (p * q) * X - X ^ (p * q) - X + 1 := by ring
    _ = X ^ (s * p) * X ^ (t * q) - X * (X ^ ((q - s) * p) * X ^ ((p - t) * q)) - X + 1 := by
          rw [hpow1, hpow2]
    _ = (X ^ (s * p) - 1) * (X ^ (t * q) - 1) -
        (X * (X ^ ((q - s) * p) * X ^ ((p - t) * q)) - X * X ^ ((q - s) * p) -
          X * X ^ ((p - t) * q) + X) := by
          rw [hpow3, hpow4]; ring
    _ = (X ^ (s * p) - 1) * (X ^ (t * q) - 1) -
        X * ((X ^ ((q - s) * p) - 1) * (X ^ ((p - t) * q) - 1)) := by ring

private lemma coeff_double_sum_le_one {p q A B c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hA : A ≤ q) (hB : B ≤ p) (m : ℕ) :
    (∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, ((X : ℤ[X]) ^ (a * p + b * q + c))).coeff m =
      if ∃ a < A, ∃ b < B, a * p + b * q + c = m then 1 else 0 := by
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  rw [finset_sum_coeff]
  simp_rw [finset_sum_coeff, coeff_X_pow]
  have hinj : ∀ a1 < A, ∀ b1 < B, ∀ a2 < A, ∀ b2 < B,
      a1 * p + b1 * q + c = a2 * p + b2 * q + c → a1 = a2 ∧ b1 = b2 := by
    intro a1 ha1 b1 hb1 a2 ha2 b2 hb2 heq
    have h1 : a1 * p + b1 * q = a2 * p + b2 * q := by omega
    have hq_dvd : (q : ℤ) ∣ (a1 : ℤ) * p - (a2 : ℤ) * p := by
      refine ⟨(b2 : ℤ) - b1, ?_⟩
      have : ((a1 * p + b1 * q : ℕ) : ℤ) = ((a2 * p + b2 * q : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at this; linarith
    have hq_dvd' : (q : ℤ) ∣ ((a1 : ℤ) - a2) * p := by
      simpa [sub_mul] using hq_dvd
    have hcopZ : IsCoprime (q : ℤ) (p : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop.symm)
    have hqa : (q : ℤ) ∣ (a1 : ℤ) - a2 := hcopZ.dvd_of_dvd_mul_right hq_dvd'
    have ha_eq : a1 = a2 := by
      rcases hqa with ⟨k, hk⟩
      have hkz : k = 0 := by nlinarith [ha1, ha2, hA]
      rw [hkz, mul_zero] at hk
      omega
    subst ha_eq
    have hb_eq : b1 = b2 := by nlinarith [hq.pos]
    exact ⟨rfl, hb_eq⟩
  split_ifs with hex
  · rcases hex with ⟨a0, ha0, b0, hb0, hm⟩
    rw [Finset.sum_eq_single a0]
    · rw [Finset.sum_eq_single b0]
      · simp [hm]
      · intro b hb hne
        rw [Finset.mem_range] at hb
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro heq
        exact hne (hinj a0 ha0 b hb a0 ha0 b0 hb0 (heq.symm.trans hm.symm)).2
      · intro h; exact absurd (Finset.mem_range.mpr hb0) h
    · intro a ha hne
      rw [Finset.mem_range] at ha
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_range] at hb
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq
      exact hne (hinj a ha b hb a0 ha0 b0 hb0 (heq.symm.trans hm.symm)).1
    · intro h; exact absurd (Finset.mem_range.mpr ha0) h
  · push_neg at hex
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at ha hb
    simp [Ne.symm (hex a ha b hb)]

private lemma coeff_cyclotomic_pq_abs_le_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (m : ℕ) : |(cyclotomic (p * q) ℤ).coeff m| ≤ 1 := by
  obtain ⟨s, t, hs1, hsq, ht1, htp, hst⟩ := exists_bezout_pq hp hq hpq
  rw [cyclotomic_pq_eq_explicit hp hq hpq hs1 hsq ht1 htp hst, coeff_sub]
  have h1 := coeff_double_sum_le_one hp hq hpq hsq.le htp.le (c := 0) m
  have h2 := coeff_double_sum_le_one hp hq hpq (Nat.sub_le q s) (Nat.sub_le p t) (c := 1) m
  simp only [add_zero] at h1
  rw [h1, h2]
  split_ifs <;> norm_num

private lemma coeff_cyclotomic_pq_eq_crt {p q s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hs1 : 1 ≤ s) (hsq : s < q) (ht1 : 1 ≤ t) (htp : t < p) (hst : s * p + t * q = p * q + 1)
    (a b : ℕ) (ha : a < q) (hb : b < p) :
    let m := if a < s ∧ b < t then a * p + b * q
             else if s ≤ a ∧ t ≤ b then (a - s) * p + (b - t) * q + 1
             else (a * p + b * q) % (p * q)
    m < p * q ∧ (m : ℤ) ≡ (a : ℤ) * p + (b : ℤ) * q [ZMOD (p * q : ℤ)] ∧
      (cyclotomic (p * q) ℤ).coeff m =
        if a < s ∧ b < t then 1 else if s ≤ a ∧ t ≤ b then -1 else 0 := by
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hPQ := cyclotomic_pq_eq_explicit hp hq hpq hs1 hsq ht1 htp hst
  have h1 : ∀ m, (∑ a' ∈ Finset.range s, ∑ b' ∈ Finset.range t, (X : ℤ[X]) ^ (a' * p + b' * q)).coeff m =
      if ∃ a' < s, ∃ b' < t, a' * p + b' * q = m then 1 else 0 := by
    intro m; simpa [add_zero] using coeff_double_sum_le_one hp hq hpq hsq.le htp.le (c := 0) m
  have h2 : ∀ m, (∑ a' ∈ Finset.range (q - s), ∑ b' ∈ Finset.range (p - t), (X : ℤ[X]) ^ (a' * p + b' * q + 1)).coeff m =
      if ∃ a' < q - s, ∃ b' < p - t, a' * p + b' * q + 1 = m then 1 else 0 := by
    intro m; exact coeff_double_sum_le_one hp hq hpq (Nat.sub_le q s) (Nat.sub_le p t) (c := 1) m
  have hcrt_uniq : ∀ (a1 b1 a2 b2 : ℕ), a1 < q → b1 < p → a2 < q → b2 < p →
      ((a1 : ℤ) * p + (b1 : ℤ) * q ≡ (a2 : ℤ) * p + (b2 : ℤ) * q [ZMOD (p * q : ℤ)]) →
      a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hmod
    have hdvd : ((p * q : ℕ) : ℤ) ∣ ((a1 : ℤ) * p + b1 * q) - ((a2 : ℤ) * p + b2 * q) :=
      Int.modEq_iff_dvd.mp hmod.symm
    have hq_dvd : (q : ℤ) ∣ ((a1 : ℤ) - a2) * p := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k * p + (b2 - b1), ?_⟩
      push_cast at hk; linarith
    have hp_dvd : (p : ℤ) ∣ ((b1 : ℤ) - b2) * q := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k * q + (a2 - a1), ?_⟩
      push_cast at hk; linarith
    have hqa : (q : ℤ) ∣ (a1 : ℤ) - a2 :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right hq_dvd
    have hpb : (p : ℤ) ∣ (b1 : ℤ) - b2 :=
      (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right hp_dvd
    rcases hqa with ⟨k1, hk1⟩
    rcases hpb with ⟨k2, hk2⟩
    have hk1z : k1 = 0 := by nlinarith
    have hk2z : k2 = 0 := by nlinarith
    rw [hk1z, mul_zero] at hk1
    rw [hk2z, mul_zero] at hk2
    exact ⟨by omega, by omega⟩
  dsimp only
  split_ifs with hA hB
  · rcases hA with ⟨has, hbt⟩
    have hmlt : a * p + b * q < p * q := by nlinarith
    refine ⟨hmlt, by push_cast; rfl, ?_⟩
    rw [hPQ, coeff_sub, h1, h2]
    have hpos : ∃ a' < s, ∃ b' < t, a' * p + b' * q = a * p + b * q := ⟨a, has, b, hbt, rfl⟩
    have hneg : ¬ ∃ a' < q - s, ∃ b' < p - t, a' * p + b' * q + 1 = a * p + b * q := by
      rintro ⟨a', ha', b', hb', heq⟩
      have hmod : ((a' + s : ℕ) : ℤ) * p + ((b' + t : ℕ) : ℤ) * q ≡
          (a : ℤ) * p + (b : ℤ) * q [ZMOD (p * q : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-1, ?_⟩
        have h1' : ((a' * p + b' * q + 1 : ℕ) : ℤ) = ((a * p + b * q : ℕ) : ℤ) := by exact_mod_cast heq
        have h2' : ((s * p + t * q : ℕ) : ℤ) = ((p * q + 1 : ℕ) : ℤ) := by exact_mod_cast hst
        push_cast at h1' h2' ⊢; linarith
      have ⟨h1eq, _⟩ := hcrt_uniq (a' + s) (b' + t) a b (by omega) (by omega) ha hb hmod
      omega
    rw [if_pos hpos, if_neg hneg]; norm_num
  · rcases hB with ⟨has, hbt⟩
    have hmlt : (a - s) * p + (b - t) * q + 1 < p * q := by
      have h1' : (a - s) * p + s * p = a * p := by rw [← Nat.add_mul, Nat.sub_add_cancel has]
      have h2' : (b - t) * q + t * q = b * q := by rw [← Nat.add_mul, Nat.sub_add_cancel hbt]
      nlinarith
    have hmod : (((a - s) * p + (b - t) * q + 1 : ℕ) : ℤ) ≡
        (a : ℤ) * p + (b : ℤ) * q [ZMOD (p * q : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨1, ?_⟩
      have h1' : ((a - s) * p + s * p : ℕ) = a * p := by rw [← Nat.add_mul, Nat.sub_add_cancel has]
      have h2' : ((b - t) * q + t * q : ℕ) = b * q := by rw [← Nat.add_mul, Nat.sub_add_cancel hbt]
      have h1z : (((a - s) * p : ℕ) : ℤ) + (s : ℤ) * p = (a : ℤ) * p := by exact_mod_cast h1'
      have h2z : (((b - t) * q : ℕ) : ℤ) + (t : ℤ) * q = (b : ℤ) * q := by exact_mod_cast h2'
      have hstz : (s : ℤ) * p + (t : ℤ) * q = (p : ℤ) * q + 1 := by exact_mod_cast hst
      push_cast; linarith
    refine ⟨hmlt, hmod, ?_⟩
    rw [hPQ, coeff_sub, h1, h2]
    have hpos : ¬ ∃ a' < s, ∃ b' < t, a' * p + b' * q = (a - s) * p + (b - t) * q + 1 := by
      rintro ⟨a', ha', b', hb', heq⟩
      have hmod' : (a' : ℤ) * p + (b' : ℤ) * q ≡ (a : ℤ) * p + (b : ℤ) * q [ZMOD (p * q : ℤ)] := by
        have hcast : ((a' * p + b' * q : ℕ) : ℤ) = (((a - s) * p + (b - t) * q + 1 : ℕ) : ℤ) := by
          exact_mod_cast heq
        push_cast at hcast
        rw [hcast]; exact hmod
      have ⟨h1eq, _⟩ := hcrt_uniq a' b' a b (by omega) (by omega) ha hb hmod'
      omega
    have hneg : ∃ a' < q - s, ∃ b' < p - t, a' * p + b' * q + 1 = (a - s) * p + (b - t) * q + 1 :=
      ⟨a - s, by omega, b - t, by omega, rfl⟩
    rw [if_neg hpos, if_pos hneg]
    norm_num
  · have hmlt : (a * p + b * q) % (p * q) < p * q := Nat.mod_lt _ (mul_pos hp.pos hq.pos)
    have hmod : (((a * p + b * q) % (p * q) : ℕ) : ℤ) ≡
        (a : ℤ) * p + (b : ℤ) * q [ZMOD (p * q : ℤ)] := by
      have := Nat.mod_modEq (a * p + b * q) (p * q)
      have := Int.natCast_modEq_iff.mpr this
      push_cast at this ⊢
      exact this
    refine ⟨hmlt, hmod, ?_⟩
    rw [hPQ, coeff_sub, h1, h2]
    have hpos : ¬ ∃ a' < s, ∃ b' < t, a' * p + b' * q = (a * p + b * q) % (p * q) := by
      rintro ⟨a', ha', b', hb', heq⟩
      have hmod' : (a' : ℤ) * p + (b' : ℤ) * q ≡ (a : ℤ) * p + (b : ℤ) * q [ZMOD (p * q : ℤ)] := by
        have hcast : ((a' * p + b' * q : ℕ) : ℤ) = (((a * p + b * q) % (p * q) : ℕ) : ℤ) := by
          exact_mod_cast heq
        push_cast at hcast
        rw [hcast]; exact hmod
      have ⟨h1eq, h2eq⟩ := hcrt_uniq a' b' a b (by omega) (by omega) ha hb hmod'
      exact hA ⟨h1eq ▸ ha', h2eq ▸ hb'⟩
    have hneg : ¬ ∃ a' < q - s, ∃ b' < p - t, a' * p + b' * q + 1 = (a * p + b * q) % (p * q) := by
      rintro ⟨a', ha', b', hb', heq⟩
      have hmod1 : ((a' + s : ℕ) : ℤ) * p + ((b' + t : ℕ) : ℤ) * q ≡
          (((a * p + b * q) % (p * q) : ℕ) : ℤ) [ZMOD (p * q : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-1, ?_⟩
        have h1' : ((a' * p + b' * q + 1 : ℕ) : ℤ) = (((a * p + b * q) % (p * q) : ℕ) : ℤ) := by
          exact_mod_cast heq
        have h2' : ((s * p + t * q : ℕ) : ℤ) = ((p * q + 1 : ℕ) : ℤ) := by exact_mod_cast hst
        push_cast at h1' h2' ⊢; linarith
      have ⟨h1eq, h2eq⟩ := hcrt_uniq (a' + s) (b' + t) a b (by omega) (by omega) ha hb (hmod1.trans hmod)
      exact hB ⟨by omega, by omega⟩
    simp [hpos, hneg]

private lemma reverse_expand_eq (d : ℕ) (hd : 0 < d) (P : ℤ[X]) :
    (expand ℤ d P).reverse = expand ℤ d P.reverse := by
  ext n
  by_cases hP : P = 0
  · subst hP; simp
  have hnd : (expand ℤ d P).natDegree = d * P.natDegree := by
    rw [natDegree_expand, mul_comm]
  rw [coeff_reverse, hnd]
  by_cases hn : n ≤ d * P.natDegree
  · rw [revAt_le hn, coeff_expand hd, coeff_expand hd]
    by_cases hdvd : d ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      have hk : k ≤ P.natDegree := by nlinarith
      have hdvd2 : d ∣ d * P.natDegree - d * k := ⟨P.natDegree - k, by rw [Nat.mul_sub]⟩
      rw [if_pos hdvd2, if_pos ⟨k, rfl⟩, ← Nat.mul_sub, Nat.mul_div_cancel_left _ hd,
          Nat.mul_div_cancel_left _ hd, coeff_reverse, revAt_le hk]
    · have hdvd2 : ¬ d ∣ d * P.natDegree - n := by
        intro h
        apply hdvd
        rcases h with ⟨k, hk⟩
        have hkle : k ≤ P.natDegree := Nat.le_of_mul_le_mul_left (by omega : d * k ≤ d * P.natDegree) hd
        refine ⟨P.natDegree - k, ?_⟩
        have hmul : d * (P.natDegree - k) = d * P.natDegree - d * k := Nat.mul_sub d P.natDegree k
        omega
      rw [if_neg hdvd2, if_neg hdvd]
  · rw [revAt_eq_self_of_lt (by omega), coeff_expand hd, coeff_expand hd]
    split_ifs with hdvd
    · rcases hdvd with ⟨k, rfl⟩
      have hk : P.natDegree < k := Nat.lt_of_mul_lt_mul_left (by omega : d * P.natDegree < d * k)
      rw [Nat.mul_div_cancel_left _ hd, coeff_reverse, revAt_eq_self_of_lt hk]
    · rfl

private lemma reverse_cyclotomic_prime {p : ℕ} (hp : p.Prime) :
    (cyclotomic p ℤ).reverse = cyclotomic p ℤ := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [cyclotomic_prime]
  have hdeg : (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i).natDegree = p - 1 := by
    rw [← cyclotomic_prime ℤ p, natDegree_cyclotomic, Nat.totient_prime hp]
  ext n
  rw [coeff_reverse, hdeg]
  simp only [finset_sum_coeff, coeff_X_pow]
  by_cases hn : n ≤ p - 1
  · rw [revAt_le hn]
    have hp1 : 1 ≤ p := hp.one_le
    have h1 : p - 1 - n < p := by omega
    have h2 : n < p := by omega
    rw [Finset.sum_eq_single (p - 1 - n), Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_range.mpr h2) h
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_range.mpr h1) h
  · rw [revAt_eq_self_of_lt (by omega)]

private lemma reverse_cyclotomic_mul_prime {n r : ℕ} (hn : 0 < n) (hr : r.Prime) (hnd : ¬ r ∣ n)
    (hrev : (cyclotomic n ℤ).reverse = cyclotomic n ℤ) :
    (cyclotomic (n * r) ℤ).reverse = cyclotomic (n * r) ℤ := by
  have h1 : expand ℤ r (cyclotomic n ℤ) = cyclotomic (n * r) ℤ * cyclotomic n ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hr hnd ℤ
  have h2 : (cyclotomic (n * r) ℤ * cyclotomic n ℤ).reverse =
      (cyclotomic (n * r) ℤ).reverse * (cyclotomic n ℤ).reverse :=
    reverse_mul_of_domain _ _
  have h3 : (expand ℤ r (cyclotomic n ℤ)).reverse = cyclotomic (n * r) ℤ * cyclotomic n ℤ := by
    rw [reverse_expand_eq r hr.pos, hrev, h1]
  rw [h1, h2, hrev] at h3
  exact mul_right_cancel₀ (cyclotomic_ne_zero n ℤ) h3

private lemma cyclotomic_pqr_mul_one_sub {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    cyclotomic (p * q * r) ℤ * (1 - X ^ (p * q)) =
      expand ℤ r (cyclotomic (p * q) ℤ) * (∑ j ∈ Finset.range p, X ^ j) * (1 - X ^ q) := by
  have hnd : ¬ r ∣ p * q := by
    intro hd
    rcases hr.dvd_mul.mp hd with h | h
    · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm
  have hexp : expand ℤ r (cyclotomic (p * q) ℤ) =
      cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hr hnd ℤ
  have hpq_id := cyclotomic_pq_mul_eq hp hq hpq
  have hgeom : (∑ j ∈ Finset.range p, (X : ℤ[X]) ^ j) * (X - 1) = X ^ p - 1 := by
    simpa [mul_one, pow_one] using geom_sum_mul_X_pow_sub_one p 1
  have hne : (X : ℤ[X]) - 1 ≠ 0 := by simpa [pow_one] using X_pow_sub_one_ne_zero Nat.one_pos
  apply mul_right_cancel₀ hne
  calc
    cyclotomic (p * q * r) ℤ * (1 - X ^ (p * q)) * (X - 1)
        = -(cyclotomic (p * q * r) ℤ * ((X ^ (p * q) - 1) * (X - 1))) := by ring
    _ = -(cyclotomic (p * q * r) ℤ * (cyclotomic (p * q) ℤ * ((X ^ p - 1) * (X ^ q - 1)))) := by
          rw [hpq_id]
    _ = -((cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ) * (X ^ p - 1) * (X ^ q - 1)) := by
          ring
    _ = -(expand ℤ r (cyclotomic (p * q) ℤ) * ((∑ j ∈ Finset.range p, X ^ j) * (X - 1)) * (X ^ q - 1)) := by
          rw [← hexp, ← hgeom]
    _ = expand ℤ r (cyclotomic (p * q) ℤ) * (∑ j ∈ Finset.range p, X ^ j) * (1 - X ^ q) * (X - 1) := by
          ring

private noncomputable def bTerm (p q r : ℕ) (x : ℤ) : ℤ :=
  if x < 0 then 0
  else ∑ m ∈ Finset.range (p * q),
    if (m * r : ℤ) ≤ x ∧ ((m * r : ℤ) ≡ x [ZMOD (p * q : ℤ)]) then
      (cyclotomic (p * q) ℤ).coeff m
    else 0

private lemma sum_expand_eq_bTerm {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (x : ℤ) (hx_lt : x < (p * q * r : ℤ)) :
    (∑ k ∈ Finset.range (x.toNat / (p * q) + 1),
      if (k * (p * q) : ℤ) ≤ x then
        (expand ℤ r (cyclotomic (p * q) ℤ)).coeff (x - k * (p * q)).toNat
      else 0) = bTerm p q r x := by
  by_cases hx0 : x < 0
  · simp only [bTerm, if_pos hx0]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnn : (0 : ℤ) ≤ (k * (p * q) : ℤ) := by positivity
    have : ¬ (k * (p * q) : ℤ) ≤ x := by linarith
    simp [this]
  · simp only [bTerm, if_neg hx0]
    have hx_nn : 0 ≤ x := le_of_not_gt hx0
    have hcop_r : Nat.Coprime r (p * q) :=
      Nat.Coprime.mul_right
        ((hr.coprime_iff_not_dvd).mpr fun hd => hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm)
        ((hr.coprime_iff_not_dvd).mpr fun hd => hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm)
    have hdeg_pq : (cyclotomic (p * q) ℤ).natDegree < p * q := by
      rw [natDegree_cyclotomic]
      exact Nat.totient_lt _ (by nlinarith [hp.two_le, hq.two_le])
    have huniq_m : ∀ m1 < p * q, ∀ m2 < p * q,
        ((m1 * r : ℤ) ≡ x [ZMOD (p * q : ℤ)]) → ((m2 * r : ℤ) ≡ x [ZMOD (p * q : ℤ)]) →
        m1 = m2 := by
      intro m1 hm1 m2 hm2 h1 h2
      have hsub : ((p * q : ℕ) : ℤ) ∣ ((m1 : ℤ) - m2) * r := by
        have h12 : (m2 * r : ℤ) ≡ (m1 * r : ℤ) [ZMOD (p * q : ℤ)] := h2.trans h1.symm
        rcases Int.modEq_iff_dvd.mp h12 with ⟨c, hc⟩
        exact ⟨c, by push_cast at hc ⊢; linarith⟩
      have hdvd : ((p * q : ℕ) : ℤ) ∣ (m1 : ℤ) - m2 :=
        (Nat.isCoprime_iff_coprime.mpr hcop_r.symm).dvd_of_dvd_mul_right hsub
      rcases hdvd with ⟨k, hk⟩
      have hkz : k = 0 := by
        have hm1z : (m1 : ℤ) < (p * q : ℕ) := by exact_mod_cast hm1
        have hm2z : (m2 : ℤ) < (p * q : ℕ) := by exact_mod_cast hm2
        nlinarith
      rw [hkz, mul_zero] at hk
      omega
    -- Bijection between valid k and valid m
    by_cases hex : ∃ m < p * q, (m * r : ℤ) ≤ x ∧ ((m * r : ℤ) ≡ x [ZMOD (p * q : ℤ)])
    · rcases hex with ⟨m0, hm0, hle0, hmod0⟩
      have hdvd0 : ((p * q : ℕ) : ℤ) ∣ x - (m0 * r : ℤ) := Int.modEq_iff_dvd.mp hmod0
      rcases hdvd0 with ⟨kz, hkz⟩
      have hpq_pos_z : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by exact_mod_cast mul_pos hp.pos hq.pos
      have hkz_nn : 0 ≤ kz := by nlinarith
      let k0 : ℕ := kz.toNat
      have hk0_eq : (k0 : ℤ) = kz := Int.toNat_of_nonneg hkz_nn
      have hk0_x : x - (k0 : ℤ) * (p * q) = (m0 * r : ℤ) := by
        push_cast at hkz; nlinarith [hk0_eq]
      have hk0_le : k0 ≤ x.toNat / (p * q) := by
        have h1 : k0 * (p * q) ≤ x.toNat := by
          have h1z : ((k0 * (p * q) : ℕ) : ℤ) ≤ (x.toNat : ℤ) := by
            rw [Int.toNat_of_nonneg hx_nn]; push_cast; nlinarith [hk0_x]
          exact_mod_cast h1z
        exact (Nat.le_div_iff_mul_le (mul_pos hp.pos hq.pos)).mpr h1
      rw [Finset.sum_eq_single k0, Finset.sum_eq_single m0]
      · have hle_k0 : (k0 * (p * q) : ℤ) ≤ x := by nlinarith [hk0_x]
        have hdiff : (x - k0 * (p * q)).toNat = m0 * r := by
          rw [hk0_x]; exact_mod_cast Int.toNat_natCast (m0 * r)
        rw [if_pos hle_k0, if_pos ⟨hle0, hmod0⟩, hdiff, coeff_expand_mul hr.pos]
      · intro m hm hne
        rw [Finset.mem_range] at hm
        rw [if_neg]
        rintro ⟨_, hmod⟩
        exact hne (huniq_m m hm m0 hm0 hmod hmod0)
      · intro h; exact absurd (Finset.mem_range.mpr hm0) h
      · intro k hk hne
        split_ifs with hlek
        · rw [coeff_expand hr.pos]
          split_ifs with hr_dvd
          · rcases hr_dvd with ⟨m, hm_eq⟩
            rw [hm_eq, Nat.mul_div_cancel_left m hr.pos]
            by_cases hmlt : m < p * q
            · have hmx : (m * r : ℤ) = x - k * (p * q) := by
                have hnn : 0 ≤ x - (k * (p * q) : ℤ) := by linarith
                have h1 : ((r * m : ℕ) : ℤ) = ((x - k * (p * q)).toNat : ℤ) := by
                  exact_mod_cast hm_eq.symm
                rw [Int.toNat_of_nonneg hnn] at h1
                push_cast at h1; linarith
              have hmod : ((m * r : ℤ) ≡ x [ZMOD (p * q : ℤ)]) := by
                rw [hmx, Int.modEq_iff_dvd]
                exact ⟨k, by push_cast; ring⟩
              have hmeq : m = m0 := huniq_m m hmlt m0 hm0 hmod hmod0
              subst hmeq
              exfalso; apply hne
              have : (k : ℤ) * (p * q) = (k0 : ℤ) * (p * q) := by linarith [hk0_x, hmx]
              have hpq_ne : ((p * q : ℤ)) ≠ 0 := by exact_mod_cast (mul_pos hp.pos hq.pos).ne'
              have : (k : ℤ) = (k0 : ℤ) := mul_right_cancel₀ hpq_ne this
              omega
            · exact coeff_eq_zero_of_natDegree_lt (by omega)
          · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk0_le)) h
    · push_neg at hex
      have hR : (∑ m ∈ Finset.range (p * q),
          if (m * r : ℤ) ≤ x ∧ ((m * r : ℤ) ≡ x [ZMOD (p * q : ℤ)]) then
            (cyclotomic (p * q) ℤ).coeff m else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [if_neg]
        rintro ⟨hle, hmod⟩
        exact hex m hm hle hmod
      rw [hR]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hlek
      · rw [coeff_expand hr.pos]
        split_ifs with hr_dvd
        · rcases hr_dvd with ⟨m, hm_eq⟩
          rw [hm_eq, Nat.mul_div_cancel_left m hr.pos]
          by_cases hmlt : m < p * q
          · exfalso
            have hmx : (m * r : ℤ) = x - k * (p * q) := by
              have hnn : 0 ≤ x - (k * (p * q) : ℤ) := by linarith
              have h1 : ((r * m : ℕ) : ℤ) = ((x - k * (p * q)).toNat : ℤ) := by
                exact_mod_cast hm_eq.symm
              rw [Int.toNat_of_nonneg hnn] at h1
              push_cast at h1; linarith
            have hle : (m * r : ℤ) ≤ x := by nlinarith [hp.pos, hq.pos]
            have hmod : ((m * r : ℤ) ≡ x [ZMOD (p * q : ℤ)]) := by
              rw [hmx, Int.modEq_iff_dvd]; exact ⟨k, by push_cast; ring⟩
            exact hex m hmlt hle hmod
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
        · rfl
      · rfl

private lemma coeff_cyclotomic_pqr_eq_kaplan {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (n : ℕ) (hn : n < p * q * r) :
    (cyclotomic (p * q * r) ℤ).coeff n =
      ∑ j ∈ Finset.range p, (bTerm p q r ((n : ℤ) - j) - bTerm p q r ((n : ℤ) - q - j)) := by
  let P := cyclotomic (p * q * r) ℤ
  let G := expand ℤ r (cyclotomic (p * q) ℤ)
  have hid := cyclotomic_pqr_mul_one_sub hp hq hr hpq hpr hqr
  have hstep : ∀ m : ℕ,
      P.coeff m - (if p * q ≤ m then P.coeff (m - p * q) else 0) =
        ∑ j ∈ Finset.range p,
          ((if j ≤ m then G.coeff (m - j) else 0) -
           (if q + j ≤ m then G.coeff (m - (q + j)) else 0)) := by
    intro m
    have hc := congrArg (fun f : ℤ[X] => f.coeff m) hid
    have hL : (P * (1 - X ^ (p * q))).coeff m =
        P.coeff m - (if p * q ≤ m then P.coeff (m - p * q) else 0) := by
      rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
    have hR1 : (G * (∑ j ∈ Finset.range p, X ^ j) * (1 - X ^ q)).coeff m =
        ∑ j ∈ Finset.range p,
          ((if j ≤ m then G.coeff (m - j) else 0) -
           (if q + j ≤ m then G.coeff (m - (q + j)) else 0)) := by
      rw [mul_sub, mul_one, coeff_sub, Finset.mul_sum, Finset.sum_mul]
      simp_rw [finset_sum_coeff, mul_assoc, ← pow_add, coeff_mul_X_pow']
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring_nf
    rw [hL, hR1] at hc
    exact hc
  -- Induct on m / (p * q)
  have hsum_k : ∀ m : ℕ, P.coeff m =
      ∑ k ∈ Finset.range (m / (p * q) + 1),
        ∑ j ∈ Finset.range p,
          ((if k * (p * q) + j ≤ m then G.coeff (m - k * (p * q) - j) else 0) -
           (if k * (p * q) + q + j ≤ m then G.coeff (m - k * (p * q) - (q + j)) else 0)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hs := hstep m
      by_cases hlt : m < p * q
      · have hdiv : m / (p * q) = 0 := Nat.div_eq_of_lt hlt
        rw [if_neg (not_le.mpr hlt), sub_zero] at hs
        rw [hdiv, Finset.sum_range_one]
        simpa using hs
      · have hge : p * q ≤ m := le_of_not_gt hlt
        rw [if_pos hge] at hs
        have hlt' : m - p * q < m := Nat.sub_lt (lt_of_lt_of_le (mul_pos hp.pos hq.pos) hge) (mul_pos hp.pos hq.pos)
        have hdiv : m / (p * q) = (m - p * q) / (p * q) + 1 := by
          rw [Nat.div_eq_sub_div (mul_pos hp.pos hq.pos) hge]
        rw [show P.coeff m = (P.coeff m - P.coeff (m - p * q)) + P.coeff (m - p * q) by ring,
            hs, ih (m - p * q) hlt', hdiv]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          have he1 : (k + 1) * (p * q) + j ≤ m ↔ k * (p * q) + j ≤ m - p * q := by
            rw [Nat.add_mul, one_mul]; omega
          have he2 : (k + 1) * (p * q) + q + j ≤ m ↔ k * (p * q) + q + j ≤ m - p * q := by
            rw [Nat.add_mul, one_mul]; omega
          have hs1 : m - (k + 1) * (p * q) - j = m - p * q - k * (p * q) - j := by
            rw [Nat.add_mul, one_mul]; omega
          have hs2 : m - (k + 1) * (p * q) - (q + j) = m - p * q - k * (p * q) - (q + j) := by
            rw [Nat.add_mul, one_mul]; omega
          simp only [he1, he2, hs1, hs2]
        · refine Finset.sum_congr rfl fun j _ => by simp
  rw [hsum_k n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_sub_distrib]
  have hB1 : (∑ k ∈ Finset.range (n / (p * q) + 1),
      if k * (p * q) + j ≤ n then G.coeff (n - k * (p * q) - j) else 0) =
      bTerm p q r ((n : ℤ) - j) := by
    have hlt_x : ((n : ℤ) - j) < (p * q * r : ℤ) := by
      have : (n : ℤ) < (p * q * r : ℤ) := by exact_mod_cast hn
      linarith
    rw [← sum_expand_eq_bTerm hp hq hr hpq hpr hqr ((n : ℤ) - j) hlt_x]
    have hle_div : ((n : ℤ) - j).toNat / (p * q) ≤ n / (p * q) :=
      Nat.div_le_div_right (by omega)
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle_div))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hcond : (k * (p * q) : ℤ) ≤ (n : ℤ) - j ↔ k * (p * q) + j ≤ n := by
        constructor <;> intro h
        · have : ((k * (p * q) + j : ℕ) : ℤ) ≤ (n : ℤ) := by push_cast; linarith
          exact_mod_cast this
        · have : ((k * (p * q) + j : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast h
          push_cast at this; linarith
      by_cases hc : k * (p * q) + j ≤ n
      · rw [if_pos (hcond.mpr hc), if_pos hc]
        congr 1
        have h1 : (((n - k * (p * q) - j : ℕ) : ℤ)) = (n : ℤ) - j - k * (p * q) := by
          have : k * (p * q) ≤ n := by omega
          have : j ≤ n - k * (p * q) := by omega
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        omega
      · rw [if_neg (mt hcond.mp hc), if_neg hc]
    · intro k hk hnot
      rw [Finset.mem_range] at hk hnot
      rw [if_neg]
      intro hle
      have h1 : k * (p * q) ≤ ((n : ℤ) - j).toNat := by
        have h1z : ((k * (p * q) : ℕ) : ℤ) ≤ (n : ℤ) - j := by push_cast; linarith
        omega
      have h2 : k ≤ ((n : ℤ) - j).toNat / (p * q) :=
        (Nat.le_div_iff_mul_le (mul_pos hp.pos hq.pos)).mpr h1
      omega
  have hB2 : (∑ k ∈ Finset.range (n / (p * q) + 1),
      if k * (p * q) + q + j ≤ n then G.coeff (n - k * (p * q) - (q + j)) else 0) =
      bTerm p q r ((n : ℤ) - q - j) := by
    have hlt_x : ((n : ℤ) - q - j) < (p * q * r : ℤ) := by
      have : (n : ℤ) < (p * q * r : ℤ) := by exact_mod_cast hn
      linarith
    rw [← sum_expand_eq_bTerm hp hq hr hpq hpr hqr ((n : ℤ) - q - j) hlt_x]
    have hle_div : ((n : ℤ) - q - j).toNat / (p * q) ≤ n / (p * q) :=
      Nat.div_le_div_right (by omega)
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle_div))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hcond : (k * (p * q) : ℤ) ≤ (n : ℤ) - q - j ↔ k * (p * q) + q + j ≤ n := by
        constructor <;> intro h
        · have : ((k * (p * q) + q + j : ℕ) : ℤ) ≤ (n : ℤ) := by push_cast; linarith
          exact_mod_cast this
        · have : ((k * (p * q) + q + j : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast h
          push_cast at this; linarith
      by_cases hc : k * (p * q) + q + j ≤ n
      · rw [if_pos (hcond.mpr hc), if_pos hc]
        congr 1
        have h1 : (((n - k * (p * q) - (q + j) : ℕ) : ℤ)) = (n : ℤ) - q - j - k * (p * q) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        omega
      · rw [if_neg (mt hcond.mp hc), if_neg hc]
    · intro k hk hnot
      rw [Finset.mem_range] at hk hnot
      rw [if_neg]
      intro hle
      have h1 : k * (p * q) ≤ ((n : ℤ) - q - j).toNat := by
        have h1z : ((k * (p * q) : ℕ) : ℤ) ≤ (n : ℤ) - q - j := by push_cast; linarith
        omega
      have h2 : k ≤ ((n : ℤ) - q - j).toNat / (p * q) :=
        (Nat.le_div_iff_mul_le (mul_pos hp.pos hq.pos)).mpr h1
      omega
  rw [hB1, hB2]

-- Exact CRT evaluation of bTerm for p = 7 < q < r
private lemma bTerm_eq_crt {q r s t : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h7q : 7 < q) (hqr : q < r)
    (hs1 : 1 ≤ s) (hsq : s < q) (ht1 : 1 ≤ t) (ht7 : t < 7) (hst : s * 7 + t * q = 7 * q + 1)
    (x : ℤ) (a b : ℕ) (ha : a < q) (hb : b < 7)
    (hmod : ((a : ℤ) * 7 + (b : ℤ) * q) * r ≡ x [ZMOD (7 * q : ℤ)]) :
    bTerm 7 q r x =
      if a < s ∧ b < t ∧ (((a * 7 + b * q : ℕ) : ℤ) * r) ≤ x then 1
      else if s ≤ a ∧ t ≤ b ∧ ((((a - s) * 7 + (b - t) * q + 1 : ℕ) : ℤ) * r) ≤ x then -1
      else 0 := by
  have hp : Nat.Prime 7 := by decide
  have h7ne : 7 ≠ q := h7q.ne
  have hcop_r : Nat.Coprime r (7 * q) :=
    Nat.Coprime.mul_right
      ((hr.coprime_iff_not_dvd).mpr fun hd =>
        (by omega : 7 ≠ r) ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm)
      ((hr.coprime_iff_not_dvd).mpr fun hd =>
        hqr.ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm)
  obtain ⟨hmlt, hmcrt, hmcoeff⟩ := coeff_cyclotomic_pq_eq_crt hp hq h7ne hs1 hsq ht1 ht7 hst a b ha hb
  set m0 := if a < s ∧ b < t then a * 7 + b * q
            else if s ≤ a ∧ t ≤ b then (a - s) * 7 + (b - t) * q + 1
            else (a * 7 + b * q) % (7 * q)
  have hm0_mod : (m0 * r : ℤ) ≡ x [ZMOD (7 * q : ℤ)] :=
    (hmcrt.mul_right (r : ℤ)).trans hmod
  have huniq : ∀ m < 7 * q, ((m * r : ℤ) ≡ x [ZMOD (7 * q : ℤ)]) → m = m0 := by
    intro m hm hmx
    have hsub : ((7 * q : ℕ) : ℤ) ∣ ((m : ℤ) - m0) * r := by
      have h12 : (m0 * r : ℤ) ≡ (m * r : ℤ) [ZMOD (7 * q : ℤ)] := hm0_mod.trans hmx.symm
      rcases Int.modEq_iff_dvd.mp h12 with ⟨c, hc⟩
      exact ⟨c, by push_cast at hc ⊢; linarith⟩
    have hdvd : ((7 * q : ℕ) : ℤ) ∣ (m : ℤ) - m0 :=
      (Nat.isCoprime_iff_coprime.mpr hcop_r.symm).dvd_of_dvd_mul_right hsub
    rcases hdvd with ⟨k, hk⟩
    have hkz : k = 0 := by
      have hm1z : (m : ℤ) < (7 * q : ℕ) := by exact_mod_cast hm
      have hm0z : (m0 : ℤ) < (7 * q : ℕ) := by exact_mod_cast hmlt
      nlinarith
    rw [hkz, mul_zero] at hk
    omega
  by_cases hx0 : x < 0
  · rw [bTerm, if_pos hx0]
    have hnn1 : (0 : ℤ) ≤ (((a * 7 + b * q : ℕ) : ℤ) * r) := by positivity
    have hnn2 : (0 : ℤ) ≤ ((((a - s) * 7 + (b - t) * q + 1 : ℕ) : ℤ) * r) := by positivity
    have h1 : ¬ (((a * 7 + b * q : ℕ) : ℤ) * r) ≤ x := by linarith
    have h2 : ¬ ((((a - s) * 7 + (b - t) * q + 1 : ℕ) : ℤ) * r) ≤ x := by linarith
    push_cast at h1 h2
    simp [h1, h2]
  · rw [bTerm, if_neg hx0]
    rw [Finset.sum_eq_single m0]
    · by_cases hA : a < s ∧ b < t
      · have hm0_val : m0 = a * 7 + b * q := if_pos hA
        have hc_val : (cyclotomic (7 * q) ℤ).coeff m0 = 1 := by rw [hmcoeff, if_pos hA]
        rw [hc_val, hm0_val]
        by_cases hle : (((a * 7 + b * q : ℕ) : ℤ) * r) ≤ x
        · rw [if_pos ⟨hle, by simpa [hm0_val] using hm0_mod⟩, if_pos ⟨hA.1, hA.2, hle⟩]
        · rw [if_neg (fun h => hle h.1), if_neg (fun h => hle h.2.2), if_neg (fun h => by omega)]
      · by_cases hB : s ≤ a ∧ t ≤ b
        · have hm0_val : m0 = (a - s) * 7 + (b - t) * q + 1 := by
            dsimp only [m0]; rw [if_neg hA, if_pos hB]
          have hc_val : (cyclotomic (7 * q) ℤ).coeff m0 = -1 := by
            rw [hmcoeff, if_neg hA, if_pos hB]
          rw [hc_val, hm0_val]
          by_cases hle : ((((a - s) * 7 + (b - t) * q + 1 : ℕ) : ℤ) * r) ≤ x
          · rw [if_pos ⟨hle, by simpa [hm0_val] using hm0_mod⟩,
                if_neg (fun h => hA ⟨h.1, h.2.1⟩), if_pos ⟨hB.1, hB.2, hle⟩]
          · rw [if_neg (fun h => hle h.1), if_neg (fun h => hA ⟨h.1, h.2.1⟩),
                if_neg (fun h => hle h.2.2)]
        · have hc_val : (cyclotomic (7 * q) ℤ).coeff m0 = 0 := by
            rw [hmcoeff, if_neg hA, if_neg hB]
          rw [hc_val, ite_self, if_neg (fun h => hA ⟨h.1, h.2.1⟩), if_neg (fun h => hB ⟨h.1, h.2.1⟩)]
    · intro m hm hne
      rw [Finset.mem_range] at hm
      rw [if_neg]
      rintro ⟨_, hmx⟩
      exact hne (huniq m hm hmx)
    · intro h; exact absurd (Finset.mem_range.mpr hmlt) h

-- One universal arithmetic lemma that kills all 4 remaining (t, D) cases across all 7 starting phases!
-- Given f : ℕ → ℕ with f j < q and ∀ j1 j2 j3 j4 < 7, j1 + j2 = j3 + j4 → (f j1 + f j2) % q = (f j3 + f j4) % q,
-- and indices j0, j1, j2, j3, j4 < 7 obtained by stepping mod 7 by 3 (or 4) from some phase,
-- with 7 * w ≤ 2 * q + 1, q ≥ 11:
--   a0, a1, a2 < w;  w ≤ a3, a4 < q;  a2 ≤ a0;  7 * a4 ≤ 7 * a0 + 3 * q;  7 * a3 ≤ 7 * a0 + 4 * q
-- is impossible!
private lemma no_five_linear {q w : ℕ} (hq : 11 ≤ q) (hw : 7 * w ≤ 2 * q + 1)
    {a0 a1 a2 a3 a4 : ℕ}
    (ha0 : a0 < w) (ha1 : a1 < w) (ha2 : a2 < w)
    (ha3_lo : w ≤ a3) (ha3_hi : a3 < q)
    (ha4_lo : w ≤ a4) (ha4_hi : a4 < q)
    (h20 : a2 ≤ a0)
    (h40 : 7 * a4 ≤ 7 * a0 + 3 * q)
    (h30 : 7 * a3 ≤ 7 * a0 + 4 * q)
    {j0 j1 j2 j3 j4 : ℕ}
    (hmod : ∀ c1 c2 c3 c4 : ℕ,
      let pick (k : ℕ) : ℕ × ℕ := match k with
        | 0 => (j0, a0) | 1 => (j1, a1) | 2 => (j2, a2) | 3 => (j3, a3) | _ => (j4, a4)
      (pick c1).1 + (pick c2).1 = (pick c3).1 + (pick c4).1 →
      ((pick c1).2 + (pick c2).2) % q = ((pick c3).2 + (pick c4).2) % q)
    (hphase :
      (j0 + j4 = j2 + j2) ∨
      (j0 + j0 = j3 + j4 ∧ j0 + j1 = j4 + j4 ∧ j0 + j3 = j1 + j2 ∧ j0 + j4 = j1 + j3) ∨
      (j0 + j1 = j4 + j4 ∧ j0 + j2 = j1 + j1) ∨
      (j0 + j0 = j3 + j4 ∧ j1 + j3 = j2 + j2 ∧ j1 + j4 = j2 + j3)) :
    False := by
  have h7a0 : 7 * a0 + 6 ≤ 2 * q := by omega
  have h7a1 : 7 * a1 + 6 ≤ 2 * q := by omega
  have h7a2 : 7 * a2 + 6 ≤ 2 * q := by omega
  have h2w : 2 * w < q := by omega
  have ha04_lt : a0 + a4 < q := by omega
  have ha14_lt : a1 + a4 < q := by omega
  rcases hphase with h0 | ⟨h1a, h1b, h1c, h1d⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b, h3c⟩
  · -- Case A: j0 + j4 = j2 + j2
    have hm := hmod 0 4 2 2 h0
    simp only at hm
    rw [Nat.mod_eq_of_lt ha04_lt, Nat.mod_eq_of_lt (by omega : a2 + a2 < q)] at hm
    omega
  · -- Case B: beta0 = 1 or 5
    have hma := hmod 0 0 3 4 h1a; simp only at hma
    have hmb := hmod 0 1 4 4 h1b; simp only at hmb
    have hmc := hmod 0 3 1 2 h1c; simp only at hmc
    have hmd := hmod 0 4 1 3 h1d; simp only at hmd
    have ha34 : a3 + a4 = a0 + a0 + q := by
      rw [Nat.mod_eq_of_lt (by omega : a0 + a0 < q)] at hma
      by_cases hlt : a3 + a4 < q
      · rw [Nat.mod_eq_of_lt hlt] at hma; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hma; omega
    have ha03 : a0 + a3 = a1 + a2 + q := by
      rw [Nat.mod_eq_of_lt (by omega : a1 + a2 < q)] at hmc
      by_cases hlt : a0 + a3 < q
      · rw [Nat.mod_eq_of_lt hlt] at hmc; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmc; omega
    have ha13 : a1 + a3 = a0 + a4 := by
      rw [Nat.mod_eq_of_lt ha04_lt] at hmd
      by_cases hlt : a1 + a3 < q
      · rw [Nat.mod_eq_of_lt hlt] at hmd; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmd; omega
    omega
  · -- Case C: beta0 = 2, 3, or 6
    have hma := hmod 0 1 4 4 h2a; simp only at hma
    have hmb := hmod 0 2 1 1 h2b; simp only at hmb
    rw [Nat.mod_eq_of_lt (by omega : a0 + a2 < q), Nat.mod_eq_of_lt (by omega : a1 + a1 < q)] at hmb
    rw [Nat.mod_eq_of_lt (by omega : a0 + a1 < q)] at hma
    by_cases hlt : a4 + a4 < q
    · rw [Nat.mod_eq_of_lt hlt] at hma; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hma; omega
  · -- Case D: beta0 = 4
    have hma := hmod 0 0 3 4 h3a; simp only at hma
    have hmb := hmod 1 3 2 2 h3b; simp only at hmb
    have hmc := hmod 1 4 2 3 h3c; simp only at hmc
    have ha34 : a3 + a4 = a0 + a0 + q := by
      rw [Nat.mod_eq_of_lt (by omega : a0 + a0 < q)] at hma
      by_cases hlt : a3 + a4 < q
      · rw [Nat.mod_eq_of_lt hlt] at hma; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hma; omega
    rw [Nat.mod_eq_of_lt (by omega : a2 + a2 < q)] at hmb
    by_cases hlt1 : a1 + a3 < q
    · rw [Nat.mod_eq_of_lt hlt1] at hmb; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmb
      rw [Nat.mod_eq_of_lt ha14_lt] at hmc
      by_cases hlt2 : a2 + a3 < q
      · rw [Nat.mod_eq_of_lt hlt2] at hmc; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmc; omega

private lemma phase_holds_general (step c0 : ℕ) (hstep : step = 3 ∨ step = 4)
    (b0 : ℕ) (hb0 : b0 < 7) {j0 j1 j2 j3 j4 : ℕ}
    (hj0 : j0 < 7) (hj1 : j1 < 7) (hj2 : j2 < 7) (hj3 : j3 < 7) (hj4 : j4 < 7)
    (he0 : (b0 + j0 * step) % 7 = c0 % 7)
    (he1 : (b0 + j1 * step) % 7 = (c0 + 1) % 7)
    (he2 : (b0 + j2 * step) % 7 = (c0 + 2) % 7)
    (he3 : (b0 + j3 * step) % 7 = (c0 + 3) % 7)
    (he4 : (b0 + j4 * step) % 7 = (c0 + 4) % 7) :
    (j0 + j4 = j2 + j2) ∨
    (j0 + j0 = j3 + j4 ∧ j0 + j1 = j4 + j4 ∧ j0 + j3 = j1 + j2 ∧ j0 + j4 = j1 + j3) ∨
    (j0 + j1 = j4 + j4 ∧ j0 + j2 = j1 + j1) ∨
    (j0 + j0 = j3 + j4 ∧ j1 + j3 = j2 + j2 ∧ j1 + j4 = j2 + j3) := by
  have huniq : ∀ (s : Fin 2) (b k j : Fin 7),
      (b.val + j.val * (if s.val = 0 then 3 else 4)) % 7 = k.val →
      j.val = ((k.val + 7 - b.val) * (if s.val = 0 then 5 else 2)) % 7 := by decide
  have hcheck : ∀ (s : Fin 2) (c b : Fin 7),
      let inv := if s.val = 0 then 5 else 2
      let j0 := (((c.val % 7) + 7 - b.val) * inv) % 7
      let j1 := ((((c.val + 1) % 7) + 7 - b.val) * inv) % 7
      let j2 := ((((c.val + 2) % 7) + 7 - b.val) * inv) % 7
      let j3 := ((((c.val + 3) % 7) + 7 - b.val) * inv) % 7
      let j4 := ((((c.val + 4) % 7) + 7 - b.val) * inv) % 7
      (j0 + j4 = j2 + j2) ∨
      (j0 + j0 = j3 + j4 ∧ j0 + j1 = j4 + j4 ∧ j0 + j3 = j1 + j2 ∧ j0 + j4 = j1 + j3) ∨
      (j0 + j1 = j4 + j4 ∧ j0 + j2 = j1 + j1) ∨
      (j0 + j0 = j3 + j4 ∧ j1 + j3 = j2 + j2 ∧ j1 + j4 = j2 + j3) := by decide
  rcases hstep with rfl | rfl
  · have h0 := huniq ⟨0, by decide⟩ ⟨b0, hb0⟩ ⟨c0 % 7, Nat.mod_lt _ (by decide)⟩ ⟨j0, hj0⟩ he0
    have h1 := huniq ⟨0, by decide⟩ ⟨b0, hb0⟩ ⟨(c0 + 1) % 7, Nat.mod_lt _ (by decide)⟩ ⟨j1, hj1⟩ he1
    have h2 := huniq ⟨0, by decide⟩ ⟨b0, hb0⟩ ⟨(c0 + 2) % 7, Nat.mod_lt _ (by decide)⟩ ⟨j2, hj2⟩ he2
    have h3 := huniq ⟨0, by decide⟩ ⟨b0, hb0⟩ ⟨(c0 + 3) % 7, Nat.mod_lt _ (by decide)⟩ ⟨j3, hj3⟩ he3
    have h4 := huniq ⟨0, by decide⟩ ⟨b0, hb0⟩ ⟨(c0 + 4) % 7, Nat.mod_lt _ (by decide)⟩ ⟨j4, hj4⟩ he4
    have hc := hcheck ⟨0, by decide⟩ ⟨c0 % 7, Nat.mod_lt _ (by decide)⟩ ⟨b0, hb0⟩
    simp only at h0 h1 h2 h3 h4 hc
    rw [h0, h1, h2, h3, h4]
    simpa [Nat.add_mod] using hc
  · have h0 := huniq ⟨1, by decide⟩ ⟨b0, hb0⟩ ⟨c0 % 7, Nat.mod_lt _ (by decide)⟩ ⟨j0, hj0⟩ he0
    have h1 := huniq ⟨1, by decide⟩ ⟨b0, hb0⟩ ⟨(c0 + 1) % 7, Nat.mod_lt _ (by decide)⟩ ⟨j1, hj1⟩ he1
    have h2 := huniq ⟨1, by decide⟩ ⟨b0, hb0⟩ ⟨(c0 + 2) % 7, Nat.mod_lt _ (by decide)⟩ ⟨j2, hj2⟩ he2
    have h3 := huniq ⟨1, by decide⟩ ⟨b0, hb0⟩ ⟨(c0 + 3) % 7, Nat.mod_lt _ (by decide)⟩ ⟨j3, hj3⟩ he3
    have h4 := huniq ⟨1, by decide⟩ ⟨b0, hb0⟩ ⟨(c0 + 4) % 7, Nat.mod_lt _ (by decide)⟩ ⟨j4, hj4⟩ he4
    have hc := hcheck ⟨1, by decide⟩ ⟨c0 % 7, Nat.mod_lt _ (by decide)⟩ ⟨b0, hb0⟩
    simp only at h0 h1 h2 h3 h4 hc
    rw [h0, h1, h2, h3, h4]
    simpa [Nat.add_mod] using hc

private lemma filter_pos_bound_all (t D : Fin 7) (X : Fin 3)
    (ht1 : 1 ≤ t.val) (hD1 : 1 ≤ D.val) :
    ((Finset.range 7).filter fun b =>
      (b < t.val ∧ b ≤ X.val ∧ (t.val ≤ (b + D.val) % 7 ∨ (b < (b + D.val) % 7 ∧ X.val < 7 - t.val + (b + D.val) % 7))) ∨
      (t.val ≤ (b + D.val) % 7 ∧ (b + D.val) % 7 - t.val ≤ X.val ∧ (b < t.val ∨ ((b + D.val) % 7 < b ∧ X.val < b)))).card ≤ 4 ∨
    (X.val = 2 ∧ ((t.val = 2 ∧ D.val = 5) ∨ (t.val = 5 ∧ D.val = 2))) := by
  revert t D X; decide

private lemma filter_neg_bound_all (t D : Fin 7) (X : Fin 3)
    (ht1 : 1 ≤ t.val) (hD1 : 1 ≤ D.val) :
    ((Finset.range 7).filter fun b =>
      ((b + D.val) % 7 < t.val ∧ (b + D.val) % 7 ≤ X.val ∧ (t.val ≤ b ∨ ((b + D.val) % 7 < b ∧ X.val < 7 - t.val + b))) ∨
      (t.val ≤ b ∧ b - t.val ≤ X.val ∧ ((b + D.val) % 7 < t.val ∨ (b < (b + D.val) % 7 ∧ X.val < (b + D.val) % 7)))).card ≤ 4 ∨
    (X.val = 2 ∧ ((t.val = 2 ∧ D.val = 2) ∨ (t.val = 5 ∧ D.val = 5))) := by
  revert t D X; decide

-- Distinct primes 7 < q < r main bound
set_option maxHeartbeats 2000000 in
private lemma distinct_primes_bound {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h7q : 7 < q) (hqr : q < r) (n : ℕ) (hn_half : n ≤ 3 * (q - 1) * (r - 1)) :
    |(cyclotomic (7 * q * r) ℤ).coeff n| ≤ 4 := by
  have hp : Nat.Prime 7 := by decide
  have h7ne : 7 ≠ q := h7q.ne
  have h7r : 7 ≠ r := (lt_trans h7q hqr).ne
  have hqr_ne : q ≠ r := hqr.ne
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hn_lt : n < 7 * q * r := by
    have hq1 : q - 1 < q := by omega
    have hr1 : r - 1 < r := by omega
    have h1 : 3 * (q - 1) * (r - 1) < 7 * q * r := by nlinarith
    exact lt_of_le_of_lt hn_half h1
  obtain ⟨s, t, hs1, hsq, ht1, ht7, hst⟩ := exists_bezout_pq hp hq h7ne
  -- Find D ∈ {1..6} with r * (7 - D) ≡ 1 [MOD 7], so (7 - D) ≡ r⁻¹ [MOD 7] and D ≡ -r⁻¹ [MOD 7]
  have hr7_cop : Nat.Coprime r 7 :=
    (hr.coprime_iff_not_dvd).mpr fun hd => h7r ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm
  have h7r_cop : Nat.Coprime (7 * r) q :=
    Nat.Coprime.mul_left
      ((hp.coprime_iff_not_dvd).mpr fun hd => h7ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
      ((hr.coprime_iff_not_dvd).mpr fun hd => hqr_ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm)
  letI : NeZero q := ⟨hq.ne_zero⟩
  letI : NeZero (7 : ℕ) := ⟨by decide⟩
  let rinv7 : ℕ := ((r : ZMod 7)⁻¹).val
  have hrinv7_lt : rinv7 < 7 := ZMod.val_lt _
  have hrinv7_mul : (rinv7 * r : ZMod 7) = 1 := by
    change (((r : ZMod 7)⁻¹).val : ZMod 7) * (r : ZMod 7) = 1
    rw [ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime r 7).mpr hr7_cop)]
  have hrinv7_pos : 1 ≤ rinv7 := by
    by_contra h
    have h0 : rinv7 = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul] at hrinv7_mul
    have : Fact (Nat.Prime 7) := ⟨hp⟩
    exact zero_ne_one hrinv7_mul
  let D : ℕ := 7 - rinv7
  have hD1 : 1 ≤ D := by omega
  have hD7 : D < 7 := by omega
  have hDr_mod : ((D : ℤ) * r ≡ -1 [ZMOD 7]) := by
    have h1 : ((7 - D : ℕ) * r : ZMod 7) = 1 := by
      have : 7 - D = rinv7 := by omega
      rwa [this]
    have h2 : ((D * r + 1 : ℕ) : ZMod 7) = 0 := by
      have hcast : ((7 - D : ℕ) : ZMod 7) = -(D : ZMod 7) := by
        rw [Nat.cast_sub hD7.le, show ((7 : ℕ) : ZMod 7) = 0 by decide, zero_sub]
      push_cast at h1 ⊢
      rw [hcast] at h1
      linear_combination -h1
    have hdvd : (7 : ℕ) ∣ D * r + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h2
    rw [Int.modEq_iff_dvd]
    rcases hdvd with ⟨k, hk⟩
    have hkz : (D : ℤ) * r + 1 = 7 * (k : ℤ) := by exact_mod_cast hk
    exact ⟨-(k : ℤ), by linarith⟩
  -- u < q with u * 7 * r ≡ 1 [MOD q]
  let u : ℕ := (((7 * r : ℕ) : ZMod q)⁻¹).val
  have hu_lt : u < q := ZMod.val_lt _
  have hu_mul : (u * (7 * r : ℕ) : ZMod q) = 1 := by
    change ((((7 * r : ℕ) : ZMod q)⁻¹).val : ZMod q) * ((7 * r : ℕ) : ZMod q) = 1
    rw [ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime (7 * r) q).mpr h7r_cop)]
  have hu_mod : ((u : ℤ) * 7 * r ≡ 1 [ZMOD (q : ℤ)]) := by
    have h1 : ((u * (7 * r) : ℕ) : ZMod q) = (1 : ZMod q) := by simpa using hu_mul
    have hpos : 1 ≤ u * (7 * r) := by
      by_contra h
      have h0 : u * (7 * r) = 0 := by omega
      rw [h0, Nat.cast_zero] at h1
      have : Fact q.Prime := ⟨hq⟩
      exact zero_ne_one h1
    have hdvd : q ∣ u * (7 * r) - 1 := by
      have h2 : ((u * (7 * r) - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hpos, h1, Nat.cast_one, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp h2
    rw [Int.modEq_iff_dvd]
    rcases hdvd with ⟨k, hk⟩
    have hnat : u * (7 * r) = q * k + 1 := by omega
    have hkz : (u : ℤ) * (7 * r) = (q : ℤ) * k + 1 := by exact_mod_cast hnat
    exact ⟨-(k : ℤ), by linarith⟩
  have hqt_mod : ((t : ℤ) * q ≡ 1 [ZMOD 7]) := by
    rw [Int.modEq_iff_dvd]
    have hstz : (s : ℤ) * 7 + (t : ℤ) * q = 7 * q + 1 := by exact_mod_cast hst
    exact ⟨(s : ℤ) - q, by linarith⟩
  -- Define α(x) < q and β(x) < 7 for any x : ℤ
  let α : ℤ → ℕ := fun x => (((x % (q : ℤ) + q) % q).toNat * u) % q
  let β : ℤ → ℕ := fun x => (((x % 7 + 7) % 7).toNat * t * rinv7) % 7
  have hα_lt : ∀ x, α x < q := fun x => Nat.mod_lt _ hq.pos
  have hβ_lt : ∀ x, β x < 7 := fun x => Nat.mod_lt _ (by decide)
  have hα_mod : ∀ x : ℤ, ((α x : ℤ) * 7 * r ≡ x [ZMOD (q : ℤ)]) := by
    intro x
    have hxq : ((((x % (q : ℤ) + q) % q).toNat : ℤ) ≡ x [ZMOD (q : ℤ)]) := by
      have hnn : 0 ≤ (x % (q : ℤ) + q) % q := Int.emod_nonneg _ (by positivity)
      rw [Int.toNat_of_nonneg hnn]
      have h1 : (x % (q : ℤ) + q) % q ≡ x % (q : ℤ) + q [ZMOD (q : ℤ)] := Int.mod_modEq _ _
      have h2 : x % (q : ℤ) + q ≡ x % (q : ℤ) [ZMOD (q : ℤ)] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
      exact (h1.trans h2).trans (Int.mod_modEq x q)
    have hα_eq : ((α x : ℤ) ≡ (((x % (q : ℤ) + q) % q).toNat : ℤ) * u [ZMOD (q : ℤ)]) := by
      have := Int.natCast_modEq_iff.mpr (Nat.mod_modEq (((x % (q : ℤ) + q) % q).toNat * u) q)
      push_cast at this ⊢; exact this
    calc
      (α x : ℤ) * 7 * r
          ≡ ((((x % (q : ℤ) + q) % q).toNat : ℤ) * u) * 7 * r [ZMOD (q : ℤ)] :=
            (hα_eq.mul_right 7).mul_right r
      _ = (((x % (q : ℤ) + q) % q).toNat : ℤ) * ((u : ℤ) * 7 * r) := by ring
      _ ≡ x * 1 [ZMOD (q : ℤ)] := hxq.mul hu_mod
      _ = x := mul_one x
  have hβ_mod : ∀ x : ℤ, ((β x : ℤ) * q * r ≡ x [ZMOD 7]) := by
    intro x
    have hx7 : ((((x % 7 + 7) % 7).toNat : ℤ) ≡ x [ZMOD 7]) := by
      have hnn : 0 ≤ (x % 7 + 7) % 7 := Int.emod_nonneg _ (by decide)
      rw [Int.toNat_of_nonneg hnn]
      have h1 : (x % 7 + 7) % 7 ≡ x % 7 + 7 [ZMOD 7] := Int.mod_modEq _ _
      have h2 : x % 7 + 7 ≡ x % 7 [ZMOD 7] := by rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
      exact (h1.trans h2).trans (Int.mod_modEq x 7)
    have hrinv_mod : ((rinv7 : ℤ) * r ≡ 1 [ZMOD 7]) := by
      have h1 : ((rinv7 * r : ℕ) : ZMod 7) = (1 : ZMod 7) := by simpa using hrinv7_mul
      have hpos : 1 ≤ rinv7 * r := Nat.mul_pos hrinv7_pos hr.pos
      have hdvd : 7 ∣ rinv7 * r - 1 := by
        have h2 : ((rinv7 * r - 1 : ℕ) : ZMod 7) = 0 := by
          rw [Nat.cast_sub hpos, h1, Nat.cast_one, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp h2
      rw [Int.modEq_iff_dvd]
      rcases hdvd with ⟨k, hk⟩
      have hnat : rinv7 * r = 7 * k + 1 := by omega
      have hkz : (rinv7 : ℤ) * r = 7 * (k : ℤ) + 1 := by exact_mod_cast hnat
      exact ⟨-(k : ℤ), by linarith⟩
    have hβ_eq : ((β x : ℤ) ≡ (((x % 7 + 7) % 7).toNat : ℤ) * t * rinv7 [ZMOD 7]) := by
      have := Int.natCast_modEq_iff.mpr (Nat.mod_modEq (((x % 7 + 7) % 7).toNat * t * rinv7) 7)
      push_cast at this ⊢; exact this
    calc
      (β x : ℤ) * q * r
          ≡ ((((x % 7 + 7) % 7).toNat : ℤ) * t * rinv7) * q * r [ZMOD 7] :=
            (hβ_eq.mul_right q).mul_right r
      _ = (((x % 7 + 7) % 7).toNat : ℤ) * ((t : ℤ) * q) * ((rinv7 : ℤ) * r) := by ring
      _ ≡ x * 1 * 1 [ZMOD 7] := (hx7.mul hqt_mod).mul hrinv_mod
      _ = x := by ring
  have hcrt_mod : ∀ x : ℤ, (((α x : ℤ) * 7 + (β x : ℤ) * q) * r ≡ x [ZMOD (7 * q : ℤ)]) := by
    intro x
    have hq_m : (((α x : ℤ) * 7 + (β x : ℤ) * q) * r ≡ x [ZMOD (q : ℤ)]) := by
      have h0 : ((β x : ℤ) * q * r ≡ 0 [ZMOD (q : ℤ)]) := by
        rw [Int.modEq_iff_dvd]; exact ⟨-((β x : ℤ) * r), by ring⟩
      calc
        ((α x : ℤ) * 7 + (β x : ℤ) * q) * r = (α x : ℤ) * 7 * r + (β x : ℤ) * q * r := by ring
        _ ≡ x + 0 [ZMOD (q : ℤ)] := (hα_mod x).add h0
        _ = x := add_zero x
    have h7_m : (((α x : ℤ) * 7 + (β x : ℤ) * q) * r ≡ x [ZMOD 7]) := by
      have h0 : ((α x : ℤ) * 7 * r ≡ 0 [ZMOD 7]) := by
        rw [Int.modEq_iff_dvd]; exact ⟨-((α x : ℤ) * r), by ring⟩
      calc
        ((α x : ℤ) * 7 + (β x : ℤ) * q) * r = (α x : ℤ) * 7 * r + (β x : ℤ) * q * r := by ring
        _ ≡ 0 + x [ZMOD 7] := h0.add (hβ_mod x)
        _ = x := zero_add x
    rw [Int.modEq_iff_dvd] at hq_m h7_m ⊢
    have hcop7q : IsCoprime (7 : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((hp.coprime_iff_not_dvd).mpr fun hd =>
        h7ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
    exact hcop7q.mul_dvd h7_m hq_m
  -- Shift properties of α and β
  have hα_shift_q : ∀ x : ℤ, α (x - q) = α x := by
    intro x
    have : (x - (q : ℤ)) % (q : ℤ) = x % (q : ℤ) := by simp
    simp only [α, this]
  have hβ_shift_q : ∀ x : ℤ, β (x - q) = (β x + D) % 7 := by
    intro x
    have h1 : ((β (x - q) : ℤ) * q * r ≡ ((β x + D : ℕ) : ℤ) * q * r [ZMOD 7]) := by
      have h2 := hβ_mod (x - q)
      have h3 : ((β x : ℤ) + D) * q * r ≡ x - q [ZMOD 7] := by
        calc
          ((β x : ℤ) + D) * q * r = (β x : ℤ) * q * r + (q : ℤ) * ((D : ℤ) * r) := by ring
          _ ≡ x + (q : ℤ) * (-1) [ZMOD 7] := (hβ_mod x).add (Int.ModEq.mul_left _ hDr_mod)
          _ = x - q := by ring
      push_cast; exact h2.trans h3.symm
    have hcop_qr7 : IsCoprime (7 : ℤ) ((q : ℤ) * r) := by
      have h1' : Nat.Coprime 7 q := (hp.coprime_iff_not_dvd).mpr fun hd =>
        h7ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
      have h2' : Nat.Coprime 7 r := (hp.coprime_iff_not_dvd).mpr fun hd =>
        h7r ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)
      exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (h1'.mul_right h2'))
    have hdvd : (7 : ℤ) ∣ ((β (x - q) : ℤ) - ((β x + D : ℕ) : ℤ)) * ((q : ℤ) * r) := by
      rcases Int.modEq_iff_dvd.mp h1.symm with ⟨c, hc⟩
      exact ⟨c, by linarith⟩
    have hdvd' : (7 : ℤ) ∣ (β (x - q) : ℤ) - ((β x + D : ℕ) : ℤ) :=
      hcop_qr7.dvd_of_dvd_mul_right hdvd
    have hmod7 : ((β (x - q) : ℕ) : ℤ) ≡ ((β x + D : ℕ) : ℤ) [ZMOD 7] :=
      Int.modEq_iff_dvd.mpr (by rcases hdvd' with ⟨k, hk⟩; exact ⟨-k, by linarith⟩)
    have hnat : β (x - q) % 7 = (β x + D) % 7 := Int.natCast_modEq_iff.mp hmod7
    rwa [Nat.mod_eq_of_lt (hβ_lt _)] at hnat
  have hα_step : ∀ x : ℤ, ∀ k : ℕ, α (x - k) = (α x + (q - (k * u) % q)) % q := by
    intro x k
    have h1 : ((α (x - k) : ℤ) * 7 * r ≡ ((α x + (q - (k * u) % q) : ℕ) : ℤ) * 7 * r [ZMOD (q : ℤ)]) := by
      have h2 := hα_mod (x - k)
      have hku : ((q - (k * u) % q : ℕ) : ℤ) ≡ -((k : ℤ) * u) [ZMOD (q : ℤ)] := by
        have hlt : (k * u) % q < q := Nat.mod_lt _ hq.pos
        rw [Nat.cast_sub hlt.le, Int.modEq_iff_dvd]
        have hdiv : (((k * u) % q : ℕ) : ℤ) + (q : ℤ) * (((k * u) / q : ℕ) : ℤ) = (k : ℤ) * u := by
          have h := Nat.mod_add_div (k * u) q
          exact_mod_cast h
        exact ⟨-(((k * u) / q : ℕ) : ℤ) - 1, by linarith⟩
      have h3 : (((α x : ℤ) + (q - (k * u) % q : ℕ)) * 7 * r ≡ x - k [ZMOD (q : ℤ)]) := by
        calc
          ((α x : ℤ) + (q - (k * u) % q : ℕ)) * 7 * r
              = (α x : ℤ) * 7 * r + ((q - (k * u) % q : ℕ) : ℤ) * 7 * r := by ring
          _ ≡ x + (-((k : ℤ) * u)) * 7 * r [ZMOD (q : ℤ)] :=
              (hα_mod x).add ((hku.mul_right 7).mul_right r)
          _ = x - (k : ℤ) * ((u : ℤ) * 7 * r) := by ring
          _ ≡ x - (k : ℤ) * 1 [ZMOD (q : ℤ)] :=
              Int.ModEq.sub_left x (Int.ModEq.mul_left _ hu_mod)
          _ = x - k := by ring
      push_cast; exact h2.trans h3.symm
    have hdvd : (q : ℤ) ∣ ((α (x - k) : ℤ) - ((α x + (q - (k * u) % q) : ℕ) : ℤ)) * (7 * r) := by
      rcases Int.modEq_iff_dvd.mp h1.symm with ⟨c, hc⟩
      exact ⟨c, by linarith⟩
    have hdvd' : (q : ℤ) ∣ (α (x - k) : ℤ) - ((α x + (q - (k * u) % q) : ℕ) : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr h7r_cop.symm).dvd_of_dvd_mul_right hdvd
    have hmodq : ((α (x - k) : ℕ) : ℤ) ≡ ((α x + (q - (k * u) % q) : ℕ) : ℤ) [ZMOD (q : ℤ)] :=
      Int.modEq_iff_dvd.mpr (by rcases hdvd' with ⟨m, hm⟩; exact ⟨-m, by linarith⟩)
    have hnat : α (x - k) % q = (α x + (q - (k * u) % q)) % q := Int.natCast_modEq_iff.mp hmodq
    rwa [Nat.mod_eq_of_lt (hα_lt _)] at hnat
  have hβ_step : ∀ x : ℤ, ∀ k : ℕ, β (x - k) = (β x + k * (t * D)) % 7 := by
    intro x k
    have h1 : ((β (x - k) : ℤ) * q * r ≡ ((β x + k * (t * D) : ℕ) : ℤ) * q * r [ZMOD 7]) := by
      have h2 := hβ_mod (x - k)
      have h3 : (((β x : ℤ) + k * (t * D)) * q * r ≡ x - k [ZMOD 7]) := by
        calc
          ((β x : ℤ) + k * (t * D)) * q * r
              = (β x : ℤ) * q * r + (k : ℤ) * ((t : ℤ) * q) * ((D : ℤ) * r) := by ring
          _ ≡ x + (k : ℤ) * 1 * (-1) [ZMOD 7] :=
              (hβ_mod x).add ((Int.ModEq.mul_left _ hqt_mod).mul hDr_mod)
          _ = x - k := by ring
      push_cast; exact h2.trans h3.symm
    have hcop_qr7 : IsCoprime (7 : ℤ) ((q : ℤ) * r) := by
      have h1' : Nat.Coprime 7 q := (hp.coprime_iff_not_dvd).mpr fun hd =>
        h7ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
      have h2' : Nat.Coprime 7 r := (hp.coprime_iff_not_dvd).mpr fun hd =>
        h7r ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)
      exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (h1'.mul_right h2'))
    have hdvd : (7 : ℤ) ∣ ((β (x - k) : ℤ) - ((β x + k * (t * D) : ℕ) : ℤ)) * ((q : ℤ) * r) := by
      rcases Int.modEq_iff_dvd.mp h1.symm with ⟨c, hc⟩
      exact ⟨c, by linarith⟩
    have hdvd' : (7 : ℤ) ∣ (β (x - k) : ℤ) - ((β x + k * (t * D) : ℕ) : ℤ) :=
      hcop_qr7.dvd_of_dvd_mul_right hdvd
    have hmod7 : ((β (x - k) : ℕ) : ℤ) ≡ ((β x + k * (t * D) : ℕ) : ℤ) [ZMOD 7] :=
      Int.modEq_iff_dvd.mpr (by rcases hdvd' with ⟨m, hm⟩; exact ⟨-m, by linarith⟩)
    have hnat : β (x - k) % 7 = (β x + k * (t * D)) % 7 := Int.natCast_modEq_iff.mp hmod7
    rwa [Nat.mod_eq_of_lt (hβ_lt _)] at hnat
  -- Define d(j) = bTerm 7 q r (n - j) - bTerm 7 q r (n - q - j)
  let d : ℕ → ℤ := fun j => bTerm 7 q r ((n : ℤ) - j) - bTerm 7 q r ((n : ℤ) - q - j)
  rw [coeff_cyclotomic_pqr_eq_kaplan hp hq hr h7ne h7r hqr_ne n hn_lt]
  -- Evaluate bTerm for n - j and n - q - j
  have hb1 : ∀ j : ℕ, bTerm 7 q r ((n : ℤ) - j) =
      if α ((n : ℤ) - j) < s ∧ β ((n : ℤ) - j) < t ∧
          (((α ((n : ℤ) - j) * 7 + β ((n : ℤ) - j) * q : ℕ) : ℤ) * r) ≤ (n : ℤ) - j then 1
      else if s ≤ α ((n : ℤ) - j) ∧ t ≤ β ((n : ℤ) - j) ∧
          ((((α ((n : ℤ) - j) - s) * 7 + (β ((n : ℤ) - j) - t) * q + 1 : ℕ) : ℤ) * r) ≤ (n : ℤ) - j then -1
      else 0 := fun j => bTerm_eq_crt hq hr h7q hqr hs1 hsq ht1 ht7 hst _ _ _ (hα_lt _) (hβ_lt _) (hcrt_mod _)
  have hb2 : ∀ j : ℕ, bTerm 7 q r ((n : ℤ) - q - j) =
      if α ((n : ℤ) - j) < s ∧ (β ((n : ℤ) - j) + D) % 7 < t ∧
          (((α ((n : ℤ) - j) * 7 + ((β ((n : ℤ) - j) + D) % 7) * q : ℕ) : ℤ) * r) ≤ (n : ℤ) - q - j then 1
      else if s ≤ α ((n : ℤ) - j) ∧ t ≤ (β ((n : ℤ) - j) + D) % 7 ∧
          ((((α ((n : ℤ) - j) - s) * 7 + ((β ((n : ℤ) - j) + D) % 7 - t) * q + 1 : ℕ) : ℤ) * r) ≤ (n : ℤ) - q - j then -1
      else 0 := by
    intro j
    have hsub : (n : ℤ) - q - j = ((n : ℤ) - j) - q := by ring
    rw [hsub]
    have h := bTerm_eq_crt hq hr h7q hqr hs1 hsq ht1 ht7 hst (((n : ℤ) - j) - q)
      (α (((n : ℤ) - j) - q)) (β (((n : ℤ) - j) - q)) (hα_lt _) (hβ_lt _) (hcrt_mod _)
    rw [hα_shift_q, hβ_shift_q] at h
    exact h
  -- Every d j ∈ {-1, 0, 1}
  have hd_range : ∀ j, d j = 1 ∨ d j = 0 ∨ d j = -1 := by
    intro j
    dsimp only [d]; rw [hb1 j, hb2 j]
    by_cases hαs : α ((n : ℤ) - j) < s
    · have hnot : ¬ s ≤ α ((n : ℤ) - j) := by omega
      simp only [hαs, hnot, true_and, false_and, ite_false]
      split_ifs <;> omega
    · have hge : s ≤ α ((n : ℤ) - j) := by omega
      simp only [hαs, hge, true_and, false_and, ite_false]
      split_ifs <;> omega
  -- Note: j ↦ β (n - j) is a bijection Finset.range 7 → Finset.range 7
  have hβ_inj : Set.InjOn (fun j : ℕ => β ((n : ℤ) - j)) (Finset.range 7 : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
    dsimp only at heq
    rw [hβ_step, hβ_step] at heq
    have hcop_tD : Nat.Coprime (t * D) 7 :=
      Nat.Coprime.mul_left
        ((Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega)))
        ((Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega)))
    have hmod : (j1 * (t * D)) % 7 = (j2 * (t * D)) % 7 := by
      have h1 : (β n + j1 * (t * D)) ≡ (β n + j2 * (t * D)) [MOD 7] := heq
      exact Nat.ModEq.add_left_cancel' (β n) h1
    have h2 : j1 ≡ j2 [MOD 7] := Nat.ModEq.cancel_right_of_coprime hcop_tD.symm hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at h2
    exact h2
  have hβ_surj : ∀ b < 7, ∃ j : ℕ, j < 7 ∧ β ((n : ℤ) - (j : ℤ)) = b := by
    have himg : (Finset.range 7).image (fun j : ℕ => β ((n : ℤ) - j)) = Finset.range 7 := by
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr (hβ_lt _)
      · rw [Finset.card_image_of_injOn hβ_inj]
    intro b hb
    have hmem : b ∈ Finset.range 7 := Finset.mem_range.mpr hb
    rw [← himg] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjb⟩
    exact ⟨j, Finset.mem_range.mp hj, hjb⟩
  -- Necessary conditions on β for d j = 1 and d j = -1 (using n < 3 * q * r)
  have hn_lt3 : (n : ℤ) < 3 * (q : ℤ) * r := by
    have h1 : 3 * (q - 1) * (r - 1) < 3 * q * r := by
      have hq1 : q - 1 < q := by omega
      have hr1 : r - 1 < r := by omega
      nlinarith
    have h2 : n < 3 * q * r := lt_of_le_of_lt hn_half h1
    exact_mod_cast h2
  have h6r : (q : ℤ) + 6 < 6 * r := by omega
  have hd_pos_cond : ∀ j < 7, d j = 1 →
      let b := β ((n : ℤ) - j)
      let bp := (b + D) % 7
      (α ((n : ℤ) - j) < s ∧ b < t ∧ (b : ℤ) * q * r ≤ n ∧
        (t ≤ bp ∨ (b < bp ∧ (n : ℤ) < ((7 - t + bp : ℕ) : ℤ) * q * r))) ∨
      (s ≤ α ((n : ℤ) - j) ∧ t ≤ bp ∧ ((bp - t : ℕ) : ℤ) * q * r < n ∧
        (b < t ∨ (bp < b ∧ (n : ℤ) < (b : ℤ) * q * r))) := by
    intro j hj hd1
    dsimp only [d] at hd1; rw [hb1 j, hb2 j] at hd1
    set a := α ((n : ℤ) - j)
    set b := β ((n : ℤ) - j)
    set bp := (b + D) % 7
    have ha_lt : a < q := hα_lt _
    have hq_posz : (0 : ℤ) < q := by exact_mod_cast hq.pos
    have hr_posz : (0 : ℤ) < r := by exact_mod_cast hr.pos
    have hqr_z : (q : ℤ) < r := by exact_mod_cast hqr
    by_cases hαs : a < s
    · left
      have hnot : ¬ s ≤ a := by omega
      simp only [hαs, hnot, true_and, false_and, ite_false] at hd1
      split_ifs at hd1 with h1 h2
      · omega
      · refine ⟨hαs, h1.1, ?_, ?_⟩
        · have h1le : ((a : ℤ) * 7 + (b : ℤ) * q) * r ≤ (n : ℤ) - j := by exact_mod_cast h1.2
          have ha0 : (0 : ℤ) ≤ (a : ℤ) * 7 := by positivity
          have hj0 : (0 : ℤ) ≤ j := by positivity
          nlinarith only [h1le, ha0, hj0, hr_posz]
        by_cases hbp : t ≤ bp
        · exact Or.inl hbp
        · right
          have hbpt : bp < t := by omega
          have h1le : ((a : ℤ) * 7 + (b : ℤ) * q) * r ≤ (n : ℤ) - j := by exact_mod_cast h1.2
          have hgt : (n : ℤ) - q - j < ((a : ℤ) * 7 + (bp : ℤ) * q) * r := by
            by_contra hle; exact h2 ⟨hbpt, by simpa [bp] using (show (((a * 7 + bp * q : ℕ) : ℤ) * r) ≤ (n : ℤ) - q - j by push_cast; exact le_of_not_gt hle)⟩
          have hlt_b : b < bp := by
            by_contra hge
            have hne : bp ≠ b := by omega
            have hstep1 : (bp : ℤ) + 1 ≤ b := by exact_mod_cast (show bp + 1 ≤ b by omega)
            have hqr_pos : (0 : ℤ) < (q : ℤ) * r := mul_pos hq_posz hr_posz
            have hdiff : ((a : ℤ) * 7 + (bp : ℤ) * q) * r + q * r ≤ ((a : ℤ) * 7 + (b : ℤ) * q) * r := by
              nlinarith only [hstep1, hqr_pos]
            nlinarith only [h1le, hgt, hdiff, hq_posz, hr_posz, hqr_z]
          refine ⟨hlt_b, ?_⟩
          have hsp : (a : ℤ) * 7 ≤ ((7 - t : ℕ) : ℤ) * q - 6 := by
            have h1' : (s : ℤ) * 7 + t * q = 7 * q + 1 := by exact_mod_cast hst
            have h2' : ((7 - t : ℕ) : ℤ) = 7 - (t : ℤ) := by omega
            have ha_le : (a : ℤ) + 1 ≤ s := by exact_mod_cast hαs
            nlinarith only [h1', h2', ha_le]
          have hupper : ((a : ℤ) * 7 + (bp : ℤ) * q) * r ≤ (((7 - t + bp : ℕ) : ℤ) * q - 6) * r := by
            have h2' : ((7 - t + bp : ℕ) : ℤ) = ((7 - t : ℕ) : ℤ) + bp := by push_cast; ring
            have hq_eq : ((7 - t + bp : ℕ) : ℤ) * q = ((7 - t : ℕ) : ℤ) * q + (bp : ℤ) * q := by rw [h2']; ring
            nlinarith only [hsp, hq_eq, hr_posz]
          have hj6 : (j : ℤ) ≤ 6 := by exact_mod_cast (show j ≤ 6 by omega)
          nlinarith only [hgt, hupper, h6r, hj6]
      · omega
      · omega
    · right
      have hge : s ≤ a := by omega
      simp only [hαs, hge, true_and, false_and, ite_false] at hd1
      split_ifs at hd1 with h1 h2 h3
      · omega
      · omega
      · refine ⟨hge, h3.1, ?_, ?_⟩
        · have h2le : (((a - s : ℕ) : ℤ) * 7 + ((bp - t : ℕ) : ℤ) * q + 1) * r ≤ (n : ℤ) - q - j := by
            have h2' : (((a - s) * 7 + (bp - t) * q + 1 : ℕ) : ℤ) * r ≤ (n : ℤ) - q - j := by simpa [bp] using h3.2
            exact_mod_cast h2'
          have hnn : (0 : ℤ) ≤ ((a - s : ℕ) : ℤ) * 7 := by positivity
          have hj0 : (0 : ℤ) ≤ j := by positivity
          nlinarith only [h2le, hnn, hj0, hq_posz, hr_posz]
        · by_cases hbt : b < t
          · exact Or.inl hbt
          · right
            have hbt' : t ≤ b := by omega
            have ha_sub : ((a - s : ℕ) : ℤ) = (a : ℤ) - s := by omega
            have hb_sub : ((b - t : ℕ) : ℤ) = (b : ℤ) - t := by omega
            have hbp_sub : ((bp - t : ℕ) : ℤ) = (bp : ℤ) - t := by omega
            have hgt : (n : ℤ) - j < (((a : ℤ) - s) * 7 + ((b : ℤ) - t) * q + 1) * r := by
              by_contra hle
              have hle' : (((a - s) * 7 + (b - t) * q + 1 : ℕ) : ℤ) * r ≤ (n : ℤ) - j := by
                have hle0 := le_of_not_gt hle
                push_cast; rw [ha_sub, hb_sub]; exact hle0
              exact h1 ⟨hbt', hle'⟩
            have h2le : (((a : ℤ) - s) * 7 + ((bp : ℤ) - t) * q + 1) * r ≤ (n : ℤ) - q - j := by
              have h2' : (((a - s) * 7 + (bp - t) * q + 1 : ℕ) : ℤ) * r ≤ (n : ℤ) - q - j := by simpa [bp] using h3.2
              have h2c : (((a - s : ℕ) : ℤ) * 7 + ((bp - t : ℕ) : ℤ) * q + 1) * r ≤ (n : ℤ) - q - j := by exact_mod_cast h2'
              rwa [ha_sub, hbp_sub] at h2c
            have hlt_b : bp < b := by
              by_contra hge'
              have hne : bp ≠ b := by omega
              have hstep1 : (b : ℤ) + 1 ≤ bp := by exact_mod_cast (show b + 1 ≤ bp by omega)
              have hqr_pos : (0 : ℤ) < (q : ℤ) * r := mul_pos hq_posz hr_posz
              have hdiff : (((a : ℤ) - s) * 7 + ((b : ℤ) - t) * q + 1) * r + q * r ≤
                  (((a : ℤ) - s) * 7 + ((bp : ℤ) - t) * q + 1) * r := by
                nlinarith only [hstep1, hqr_pos]
              nlinarith only [hgt, h2le, hdiff, hq_posz, hr_posz]
            refine ⟨hlt_b, ?_⟩
            have hsp : ((a : ℤ) - s) * 7 + 1 ≤ (t : ℤ) * q - 7 := by
              have h1' : (s : ℤ) * 7 + t * q = 7 * q + 1 := by exact_mod_cast hst
              have ha_le : (a : ℤ) + 1 ≤ q := by exact_mod_cast ha_lt
              nlinarith only [h1', ha_le]
            have hupper : (((a : ℤ) - s) * 7 + ((b : ℤ) - t) * q + 1) * r ≤ ((b : ℤ) * q - 7) * r := by
              nlinarith only [hsp, hr_posz]
            have hj6 : (j : ℤ) ≤ 6 := by exact_mod_cast (show j ≤ 6 by omega)
            nlinarith only [hgt, hupper, hr_posz, hqr_z, hq_posz, hj6]
      · omega
  have hd_neg_cond : ∀ j < 7, d j = -1 →
      let b := β ((n : ℤ) - j)
      let bp := (b + D) % 7
      (α ((n : ℤ) - j) < s ∧ bp < t ∧ (bp : ℤ) * q * r ≤ n ∧
        (t ≤ b ∨ (bp < b ∧ (n : ℤ) < ((7 - t + b : ℕ) : ℤ) * q * r))) ∨
      (s ≤ α ((n : ℤ) - j) ∧ t ≤ b ∧ ((b - t : ℕ) : ℤ) * q * r < n ∧
        (bp < t ∨ (b < bp ∧ (n : ℤ) < (bp : ℤ) * q * r))) := by
    intro j hj hd1
    dsimp only [d] at hd1; rw [hb1 j, hb2 j] at hd1
    set a := α ((n : ℤ) - j)
    set b := β ((n : ℤ) - j)
    set bp := (b + D) % 7
    have ha_lt : a < q := hα_lt _
    have hq_posz : (0 : ℤ) < q := by exact_mod_cast hq.pos
    have hr_posz : (0 : ℤ) < r := by exact_mod_cast hr.pos
    have hqr_z : (q : ℤ) < r := by exact_mod_cast hqr
    by_cases hαs : a < s
    · left
      have hnot : ¬ s ≤ a := by omega
      simp only [hαs, hnot, true_and, false_and, ite_false] at hd1
      split_ifs at hd1 with h1 h2 h3
      · omega
      · omega
      · have h2le : ((a : ℤ) * 7 + (bp : ℤ) * q) * r ≤ (n : ℤ) - q - j := by
          have h2' : (((a * 7 + bp * q : ℕ) : ℤ) * r) ≤ (n : ℤ) - q - j := by simpa [bp] using h3.2
          exact_mod_cast h2'
        refine ⟨hαs, h3.1, ?_, ?_⟩
        · have ha0 : (0 : ℤ) ≤ (a : ℤ) * 7 := by positivity
          have hj0 : (0 : ℤ) ≤ j := by positivity
          nlinarith only [h2le, ha0, hj0, hq_posz, hr_posz]
        by_cases hbt : t ≤ b
        · exact Or.inl hbt
        · right
          have hbt' : b < t := by omega
          have hgt : (n : ℤ) - j < ((a : ℤ) * 7 + (b : ℤ) * q) * r := by
            by_contra hle; exact h1 ⟨hbt', by push_cast; exact le_of_not_gt hle⟩
          have hlt_b : bp < b := by
            by_contra hge
            have hne : bp ≠ b := by omega
            have hstep1 : (b : ℤ) + 1 ≤ bp := by exact_mod_cast (show b + 1 ≤ bp by omega)
            have hqr_pos : (0 : ℤ) < (q : ℤ) * r := mul_pos hq_posz hr_posz
            have hdiff : ((a : ℤ) * 7 + (b : ℤ) * q) * r + q * r ≤ ((a : ℤ) * 7 + (bp : ℤ) * q) * r := by
              nlinarith only [hstep1, hqr_pos]
            nlinarith only [h2le, hgt, hdiff, hq_posz, hr_posz]
          refine ⟨hlt_b, ?_⟩
          have hsp : (a : ℤ) * 7 ≤ ((7 - t : ℕ) : ℤ) * q - 6 := by
            have h1' : (s : ℤ) * 7 + t * q = 7 * q + 1 := by exact_mod_cast hst
            have h2' : ((7 - t : ℕ) : ℤ) = 7 - (t : ℤ) := by omega
            have ha_le : (a : ℤ) + 1 ≤ s := by exact_mod_cast hαs
            nlinarith only [h1', h2', ha_le]
          have hupper : ((a : ℤ) * 7 + (b : ℤ) * q) * r ≤ (((7 - t + b : ℕ) : ℤ) * q - 6) * r := by
            have h2' : ((7 - t + b : ℕ) : ℤ) = ((7 - t : ℕ) : ℤ) + b := by push_cast; ring
            have hq_eq : ((7 - t + b : ℕ) : ℤ) * q = ((7 - t : ℕ) : ℤ) * q + (b : ℤ) * q := by rw [h2']; ring
            nlinarith only [hsp, hq_eq, hr_posz]
          have hj6 : (j : ℤ) ≤ 6 := by exact_mod_cast (show j ≤ 6 by omega)
          nlinarith only [hgt, hupper, h6r, hj6, hq_posz]
      · omega
    · right
      have hge : s ≤ a := by omega
      simp only [hαs, hge, true_and, false_and, ite_false] at hd1
      split_ifs at hd1 with h1 h2
      · omega
      · refine ⟨hge, h1.1, ?_, ?_⟩
        · have h1le : (((a - s : ℕ) : ℤ) * 7 + ((b - t : ℕ) : ℤ) * q + 1) * r ≤ (n : ℤ) - j := by
            exact_mod_cast h1.2
          have hnn : (0 : ℤ) ≤ ((a - s : ℕ) : ℤ) * 7 := by positivity
          have hj0 : (0 : ℤ) ≤ j := by positivity
          nlinarith only [h1le, hnn, hj0, hr_posz]
        · by_cases hbpt : bp < t
          · exact Or.inl hbpt
          · right
            have hbp' : t ≤ bp := by omega
            have ha_sub : ((a - s : ℕ) : ℤ) = (a : ℤ) - s := by omega
            have hb_sub : ((b - t : ℕ) : ℤ) = (b : ℤ) - t := by omega
            have hbp_sub : ((bp - t : ℕ) : ℤ) = (bp : ℤ) - t := by omega
            have h1le' : (((a : ℤ) - s) * 7 + ((b : ℤ) - t) * q + 1) * r ≤ (n : ℤ) - j := by
              have h1c : (((a - s : ℕ) : ℤ) * 7 + ((b - t : ℕ) : ℤ) * q + 1) * r ≤ (n : ℤ) - j := by
                exact_mod_cast h1.2
              rwa [ha_sub, hb_sub] at h1c
            have hgt : (n : ℤ) - q - j < (((a : ℤ) - s) * 7 + ((bp : ℤ) - t) * q + 1) * r := by
              by_contra hle
              have hle' : (((a - s) * 7 + (bp - t) * q + 1 : ℕ) : ℤ) * r ≤ (n : ℤ) - q - j := by
                have hle0 := le_of_not_gt hle
                push_cast
                rw [ha_sub, hbp_sub]
                exact hle0
              exact h2 ⟨hbp', by simpa [bp] using hle'⟩
            have hlt_b : b < bp := by
              by_contra hge'
              have hne : bp ≠ b := by omega
              have hstep1 : (bp : ℤ) + 1 ≤ b := by exact_mod_cast (show bp + 1 ≤ b by omega)
              have hdiff : (((a : ℤ) - s) * 7 + ((bp : ℤ) - t) * q + 1) * r + q * r ≤
                  (((a : ℤ) - s) * 7 + ((b : ℤ) - t) * q + 1) * r := by
                have hqr_pos : (0 : ℤ) < (q : ℤ) * r := mul_pos hq_posz hr_posz
                nlinarith only [hstep1, hqr_pos]
              nlinarith only [hgt, h1le', hdiff, hq_posz, hr_posz, hqr_z]
            refine ⟨hlt_b, ?_⟩
            have hsp : ((a : ℤ) - s) * 7 + 1 ≤ (t : ℤ) * q - 7 := by
              have h1' : (s : ℤ) * 7 + t * q = 7 * q + 1 := by exact_mod_cast hst
              have ha_le : (a : ℤ) + 1 ≤ q := by exact_mod_cast ha_lt
              nlinarith only [h1', ha_le]
            have hupper : (((a : ℤ) - s) * 7 + ((bp : ℤ) - t) * q + 1) * r ≤ ((bp : ℤ) * q - 7) * r := by
              nlinarith only [hsp, hr_posz]
            have hj6 : (j : ℤ) ≤ 6 := by exact_mod_cast (show j ≤ 6 by omega)
            nlinarith only [hgt, hupper, h6r, hj6, hr_posz]
      · omega
      · omega
  -- Helper: to bound |∑ j ∈ range 7, d j| ≤ 4, it suffices to show pos ≤ 4 and neg ≤ 4
  let Spos := (Finset.range 7).filter (fun j => d j = 1)
  let Sneg := (Finset.range 7).filter (fun j => d j = -1)
  have hsum_eq : ∑ j ∈ Finset.range 7, d j = (Spos.card : ℤ) - (Sneg.card : ℤ) := by
    have h1 : ∀ j ∈ Finset.range 7,
        d j = (if d j = 1 then (1 : ℤ) else 0) - (if d j = -1 then (1 : ℤ) else 0) := by
      intro j _
      rcases hd_range j with h | h | h <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    simp [Spos, Sneg]
  rw [hsum_eq]
  -- Also map Spos and Sneg to their β-images in Finset.range 7!
  have hcard_pos : Spos.card = (Spos.image (fun j : ℕ => β ((n : ℤ) - j))).card :=
    (Finset.card_image_of_injOn (hβ_inj.mono (by intro j hj; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1))).symm
  have hcard_neg : Sneg.card = (Sneg.image (fun j : ℕ => β ((n : ℤ) - j))).card :=
    (Finset.card_image_of_injOn (hβ_inj.mono (by intro j hj; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1))).symm
  -- Determine integer floor X = n / (q * r) ∈ {0, 1, 2}
  let X : ℕ := n / (q * r)
  have hX_lt : X < 3 := (Nat.div_lt_iff_lt_mul (mul_pos hq.pos hr.pos)).mpr (by
    have h : (n : ℤ) < 3 * ((q : ℤ) * r) := by linarith only [hn_lt3]
    exact_mod_cast h)
  have hX_lo : (X : ℤ) * q * r ≤ n := by
    have h := Nat.div_mul_le_self n (q * r)
    have h' : X * q * r ≤ n := by simpa [mul_assoc] using h
    exact_mod_cast h'
  have hX_hi : (n : ℤ) < ((X + 1 : ℕ) : ℤ) * q * r := by
    have h : n < (q * r) * (X + 1) := Nat.lt_mul_div_succ n (mul_pos hq.pos hr.pos)
    have h' : n < (X + 1) * q * r := by
      have hm : (q * r) * (X + 1) = (X + 1) * q * r := by ring
      exact hm ▸ h
    exact_mod_cast h'
  have hle_X_of_mul : ∀ m : ℕ, (m : ℤ) * q * r ≤ n → m ≤ X := by
    intro m hm
    have hqr_pos : (0 : ℤ) < (q : ℤ) * r := mul_pos (by exact_mod_cast hq.pos) (by exact_mod_cast hr.pos)
    have h1 : (m : ℤ) * ((q : ℤ) * r) < ((X + 1 : ℕ) : ℤ) * ((q : ℤ) * r) := by
      have hm' : (m : ℤ) * ((q : ℤ) * r) ≤ n := by linarith only [hm]
      have hx' : (n : ℤ) < ((X + 1 : ℕ) : ℤ) * ((q : ℤ) * r) := by linarith only [hX_hi]
      linarith only [hm', hx']
    have h2 : (m : ℤ) < ((X + 1 : ℕ) : ℤ) := lt_of_mul_lt_mul_right h1 hqr_pos.le
    have h3 : m < X + 1 := by exact_mod_cast h2
    omega
  have hlt_of_mul_gt : ∀ m : ℕ, (n : ℤ) < (m : ℤ) * q * r → X < m := by
    intro m hm
    have hqr_pos : (0 : ℤ) < (q : ℤ) * r := mul_pos (by exact_mod_cast hq.pos) (by exact_mod_cast hr.pos)
    have h1 : (X : ℤ) * ((q : ℤ) * r) < (m : ℤ) * ((q : ℤ) * r) := by
      have hm' : (n : ℤ) < (m : ℤ) * ((q : ℤ) * r) := by linarith only [hm]
      have hx' : (X : ℤ) * ((q : ℤ) * r) ≤ n := by linarith only [hX_lo]
      linarith only [hm', hx']
    have h2 : (X : ℤ) < (m : ℤ) := lt_of_mul_lt_mul_right h1 hqr_pos.le
    exact_mod_cast h2
  -- Helper: if b ∈ Spos.image β, then b satisfies the pure-integer condition (t, D, X)
  have hmem_pos : ∀ b ∈ Spos.image (fun j : ℕ => β ((n : ℤ) - j)),
      b < 7 ∧
      ((b < t ∧ b ≤ X ∧ (t ≤ (b + D) % 7 ∨ (b < (b + D) % 7 ∧ X < 7 - t + (b + D) % 7))) ∨
       (t ≤ (b + D) % 7 ∧ (b + D) % 7 - t ≤ X ∧ (b < t ∨ ((b + D) % 7 < b ∧ X < b)))) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
    have hj7 : j < 7 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hdj : d j = 1 := (Finset.mem_filter.mp hj).2
    refine ⟨hβ_lt _, ?_⟩
    rcases hd_pos_cond j hj7 hdj with ⟨_, hbt, hle, hdisj⟩ | ⟨_, hbpt, hlt, hdisj⟩
    · left
      refine ⟨hbt, hle_X_of_mul _ hle, ?_⟩
      rcases hdisj with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, hlt_of_mul_gt _ h2⟩
    · right
      refine ⟨hbpt, hle_X_of_mul _ hlt.le, ?_⟩
      rcases hdisj with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, hlt_of_mul_gt _ h2⟩
  have hmem_neg : ∀ b ∈ Sneg.image (fun j : ℕ => β ((n : ℤ) - j)),
      b < 7 ∧
      (((b + D) % 7 < t ∧ (b + D) % 7 ≤ X ∧ (t ≤ b ∨ ((b + D) % 7 < b ∧ X < 7 - t + b))) ∨
       (t ≤ b ∧ b - t ≤ X ∧ ((b + D) % 7 < t ∨ (b < (b + D) % 7 ∧ X < (b + D) % 7)))) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
    have hj7 : j < 7 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hdj : d j = -1 := (Finset.mem_filter.mp hj).2
    refine ⟨hβ_lt _, ?_⟩
    rcases hd_neg_cond j hj7 hdj with ⟨_, hbpt, hle, hdisj⟩ | ⟨_, hbt, hlt, hdisj⟩
    · left
      refine ⟨hbpt, hle_X_of_mul _ hle, ?_⟩
      rcases hdisj with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, hlt_of_mul_gt _ h2⟩
    · right
      refine ⟨hbt, hle_X_of_mul _ hlt.le, ?_⟩
      rcases hdisj with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, hlt_of_mul_gt _ h2⟩
  -- Helper to bound card of a subset of Finset.range 7 by an explicit decidable filter
  have hcard_filter_pos : Spos.card ≤
      ((Finset.range 7).filter fun b =>
        (b < t ∧ b ≤ X ∧ (t ≤ (b + D) % 7 ∨ (b < (b + D) % 7 ∧ X < 7 - t + (b + D) % 7))) ∨
        (t ≤ (b + D) % 7 ∧ (b + D) % 7 - t ≤ X ∧ (b < t ∨ ((b + D) % 7 < b ∧ X < b)))).card := by
    rw [hcard_pos]
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨hb7, hcond⟩ := hmem_pos b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb7, hcond⟩
  have hcard_filter_neg : Sneg.card ≤
      ((Finset.range 7).filter fun b =>
        ((b + D) % 7 < t ∧ (b + D) % 7 ≤ X ∧ (t ≤ b ∨ ((b + D) % 7 < b ∧ X < 7 - t + b))) ∨
        (t ≤ b ∧ b - t ≤ X ∧ ((b + D) % 7 < t ∨ (b < (b + D) % 7 ∧ X < (b + D) % 7)))).card := by
    rw [hcard_neg]
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨hb7, hcond⟩ := hmem_neg b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb7, hcond⟩
  -- Key modular linearity for α(n - j) and shifted α'(n - j) = (α(n - j) + q - s) % q:
  have hα_lin : ∀ (c : ℕ) (j1 j2 j3 j4 : ℕ), j1 + j2 = j3 + j4 →
      (((α ((n : ℤ) - j1) + c) % q) + ((α ((n : ℤ) - j2) + c) % q)) % q =
      (((α ((n : ℤ) - j3) + c) % q) + ((α ((n : ℤ) - j4) + c) % q)) % q := by
    intro c j1 j2 j3 j4 hj
    have h1 : ∀ j : ℕ, ((α ((n : ℤ) - j) + c : ℕ) : ℤ) ≡ (α n : ℤ) + c - (j : ℤ) * u [ZMOD (q : ℤ)] := by
      intro j
      rw [hα_step n j]
      have hlt : (j * u) % q < q := Nat.mod_lt _ hq.pos
      have hdiv : (((j * u) % q : ℕ) : ℤ) + (q : ℤ) * (((j * u) / q : ℕ) : ℤ) = (j : ℤ) * u := by
        have h := Nat.mod_add_div (j * u) q
        exact_mod_cast h
      have hmod1 : (((α n + (q - (j * u) % q)) % q : ℕ) : ℤ) ≡
          ((α n + (q - (j * u) % q) : ℕ) : ℤ) [ZMOD (q : ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      have hmod2 : ((α n + (q - (j * u) % q) : ℕ) : ℤ) ≡ (α n : ℤ) - (j : ℤ) * u [ZMOD (q : ℤ)] := by
        rw [Nat.cast_add, Nat.cast_sub hlt.le, Int.modEq_iff_dvd]
        exact ⟨-(((j * u) / q : ℕ) : ℤ) - 1, by linarith⟩
      push_cast
      exact ((hmod1.trans hmod2).add_right (c : ℤ)).trans (by rw [show (α n : ℤ) - (j : ℤ) * u + c = (α n : ℤ) + c - (j : ℤ) * u by ring])
    have hL : ((((α ((n : ℤ) - j1) + c) % q + (α ((n : ℤ) - j2) + c) % q : ℕ) : ℤ) ≡
        ((α n : ℤ) + c - (j1 : ℤ) * u) + ((α n : ℤ) + c - (j2 : ℤ) * u) [ZMOD (q : ℤ)]) := by
      push_cast
      exact ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).trans (h1 j1)).add
            ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).trans (h1 j2))
    have hR : ((((α ((n : ℤ) - j3) + c) % q + (α ((n : ℤ) - j4) + c) % q : ℕ) : ℤ) ≡
        ((α n : ℤ) + c - (j3 : ℤ) * u) + ((α n : ℤ) + c - (j4 : ℤ) * u) [ZMOD (q : ℤ)]) := by
      push_cast
      exact ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).trans (h1 j3)).add
            ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).trans (h1 j4))
    have heq_rhs : ((α n : ℤ) + c - (j1 : ℤ) * u) + ((α n : ℤ) + c - (j2 : ℤ) * u) =
        ((α n : ℤ) + c - (j3 : ℤ) * u) + ((α n : ℤ) + c - (j4 : ℤ) * u) := by
      have hjz : (j1 : ℤ) + j2 = (j3 : ℤ) + j4 := by exact_mod_cast hj
      linear_combination -(u : ℤ) * hjz
    rw [heq_rhs] at hL
    exact Int.natCast_modEq_iff.mp (hL.trans hR.symm)
  -- Helper: bound |Spos - Sneg| ≤ 4 once Spos.card ≤ 4 and Sneg.card ≤ 4
  suffices hboth : Spos.card ≤ 4 ∧ Sneg.card ≤ 4 by
    have h1 : (Spos.card : ℤ) ≤ 4 := by exact_mod_cast hboth.1
    have h2 : (Sneg.card : ℤ) ≤ 4 := by exact_mod_cast hboth.2
    rw [abs_le]; constructor <;> linarith
  -- Check if pure filter bound already kills both, else handle the 4 (t, D, X=2) cases
  have hq11 : 11 ≤ q := by
    have h8 : q ≠ 8 := by intro h; subst h; exact absurd hq (by decide)
    have h9 : q ≠ 9 := by intro h; subst h; exact absurd hq (by decide)
    have h10 : q ≠ 10 := by intro h; subst h; exact absurd hq (by decide)
    omega
  -- Helper to extract witness j < 7 with β(n - j) = b and d j = val from card = 5
  have hget_pos : ∀ (T : Finset ℕ), Spos.image (fun j : ℕ => β ((n : ℤ) - j)) ⊆ T →
      T.card = 5 → 5 ≤ Spos.card → ∀ b ∈ T, ∃ j : ℕ, j < 7 ∧ β ((n : ℤ) - (j : ℤ)) = b ∧ d j = 1 := by
    intro T hsub hT5 hS5 b hb
    have heq : Spos.image (fun j : ℕ => β ((n : ℤ) - j)) = T :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq] at hb
    rcases Finset.mem_image.mp hb with ⟨j, hj, hjb⟩
    exact ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1, hjb, (Finset.mem_filter.mp hj).2⟩
  have hget_neg : ∀ (T : Finset ℕ), Sneg.image (fun j : ℕ => β ((n : ℤ) - j)) ⊆ T →
      T.card = 5 → 5 ≤ Sneg.card → ∀ b ∈ T, ∃ j : ℕ, j < 7 ∧ β ((n : ℤ) - (j : ℤ)) = b ∧ d j = -1 := by
    intro T hsub hT5 hS5 b hb
    have heq : Sneg.image (fun j : ℕ => β ((n : ℤ) - j)) = T :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq] at hb
    rcases Finset.mem_image.mp hb with ⟨j, hj, hjb⟩
    exact ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1, hjb, (Finset.mem_filter.mp hj).2⟩
  -- Use the two instant decidable bounds instead of 108-way interval_cases!
  constructor
  · rcases filter_pos_bound_all ⟨t, ht7⟩ ⟨D, hD7⟩ ⟨X, hX_lt⟩ ht1 hD1 with hle4 | ⟨hX2, ⟨ht2, hD5⟩ | ⟨ht5, hD2⟩⟩
    · exact le_trans hcard_filter_pos hle4
    · -- Case t = 2, D = 5, X = 2 (Spos ≤ 5 with T = {4, 5, 6, 0, 1})
      dsimp only at hX2 ht2 hD5
      by_contra hgt
      have hS5 : 5 ≤ Spos.card := by omega
      have hsub : Spos.image (fun j : ℕ => β ((n : ℤ) - j)) ⊆ ({4, 5, 6, 0, 1} : Finset ℕ) := by
        intro b hb
        obtain ⟨hb7, hcond⟩ := hmem_pos b hb
        rw [hX2, ht2, hD5] at hcond
        interval_cases b <;> (try exact absurd hcond (by decide)) <;> decide
      obtain ⟨j0, hj0, hβ0, hd0⟩ := hget_pos {4, 5, 6, 0, 1} hsub (by decide) hS5 4 (by decide)
      obtain ⟨j1, hj1, hβ1, hd1⟩ := hget_pos {4, 5, 6, 0, 1} hsub (by decide) hS5 5 (by decide)
      obtain ⟨j2, hj2, hβ2, hd2⟩ := hget_pos {4, 5, 6, 0, 1} hsub (by decide) hS5 6 (by decide)
      obtain ⟨j3, hj3, hβ3, hd3⟩ := hget_pos {4, 5, 6, 0, 1} hsub (by decide) hS5 0 (by decide)
      obtain ⟨j4, hj4, hβ4, hd4⟩ := hget_pos {4, 5, 6, 0, 1} hsub (by decide) hS5 1 (by decide)
      let w := q - s
      have hw : 7 * w ≤ 2 * q + 1 := by rw [ht2] at hst; omega
      have h0' : s ≤ α ((n : ℤ) - j0) ∧ (n : ℤ) - j0 < ((((α ((n : ℤ) - j0) - s) * 7 + 2 * q + 1 : ℕ) : ℤ) * r) := by
        dsimp only [d] at hd0; rw [hb1 j0, hb2 j0, hβ0, ht2, hD5] at hd0
        by_cases ha : α ((n : ℤ) - j0) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j0) := by omega
          simp [ha, hnot] at hd0
        · have hge : s ≤ α ((n : ℤ) - j0) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd0
          split_ifs at hd0 with h1 h2 <;> try omega
          refine ⟨hge, ?_⟩; by_contra hle; exact h1 ⟨by decide, by simpa using le_of_not_gt hle⟩
      have h1' : s ≤ α ((n : ℤ) - j1) := by
        rcases hd_pos_cond j1 hj1 hd1 with ⟨_, hlt, _, _⟩ | ⟨hge, _, _, _⟩
        · rw [hβ1, ht2] at hlt; omega
        · exact hge
      have h2' : s ≤ α ((n : ℤ) - j2) ∧ ((((α ((n : ℤ) - j2) - s) * 7 + 2 * q + 1 : ℕ) : ℤ) * r) ≤ (n : ℤ) - q - j2 := by
        dsimp only [d] at hd2; rw [hb1 j2, hb2 j2, hβ2, ht2, hD5] at hd2
        by_cases ha : α ((n : ℤ) - j2) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j2) := by omega
          simp [ha, hnot] at hd2
        · have hge : s ≤ α ((n : ℤ) - j2) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd2
          split_ifs at hd2 with h1 h2 h3 <;> try omega
          exact ⟨hge, by simpa using h3.2⟩
      have h3' : α ((n : ℤ) - j3) < s ∧ (((α ((n : ℤ) - j3) * 7 : ℕ) : ℤ) * r) ≤ (n : ℤ) - j3 := by
        dsimp only [d] at hd3; rw [hb1 j3, hb2 j3, hβ3, ht2, hD5] at hd3
        by_cases ha : α ((n : ℤ) - j3) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j3) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd3
          split_ifs at hd3 with h1 h2 <;> try omega
          exact ⟨ha, by simpa using h1.2⟩
        · have hge : s ≤ α ((n : ℤ) - j3) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd3
          split_ifs at hd3 with h1 h2 h3 <;> try omega
          exfalso; have := h3.2; push_cast at this; have hq_p : (0 : ℤ) < q := by exact_mod_cast hq.pos
          have hr_p : (0 : ℤ) < r := by exact_mod_cast hr.pos
          have hnn : (0 : ℤ) ≤ ((α ((n : ℤ) - j3) - s : ℕ) : ℤ) * 7 := by positivity
          have hj0' : (0 : ℤ) ≤ j3 := by positivity
          nlinarith only [this, hn_lt3, hq_p, hr_p, hnn, hj0']
      have h4' : α ((n : ℤ) - j4) < s ∧ (((α ((n : ℤ) - j4) * 7 + q : ℕ) : ℤ) * r) ≤ (n : ℤ) - j4 := by
        dsimp only [d] at hd4; rw [hb1 j4, hb2 j4, hβ4, ht2, hD5] at hd4
        by_cases ha : α ((n : ℤ) - j4) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j4) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd4
          split_ifs at hd4 with h1 h2 <;> try omega
          exact ⟨ha, by simpa using h1.2⟩
        · have hge : s ≤ α ((n : ℤ) - j4) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd4
          split_ifs at hd4 with h1 h2 h3 <;> try omega
          exfalso; have := h3.2; push_cast at this; have hq_p : (0 : ℤ) < q := by exact_mod_cast hq.pos
          have hr_p : (0 : ℤ) < r := by exact_mod_cast hr.pos
          have hnn : (0 : ℤ) ≤ ((α ((n : ℤ) - j4) - s : ℕ) : ℤ) * 7 := by positivity
          have hj0' : (0 : ℤ) ≤ j4 := by positivity
          nlinarith only [this, hn_lt3, hq_p, hr_p, hnn, hj0']
      let a0 := (α ((n : ℤ) - j0) + (q - s)) % q
      let a1 := (α ((n : ℤ) - j1) + (q - s)) % q
      let a2 := (α ((n : ℤ) - j2) + (q - s)) % q
      let a3 := (α ((n : ℤ) - j3) + (q - s)) % q
      let a4 := (α ((n : ℤ) - j4) + (q - s)) % q
      have ha0_eq : a0 = α ((n : ℤ) - j0) - s := by
        dsimp only [a0]
        have h1 : α ((n : ℤ) - j0) + (q - s) = q + (α ((n : ℤ) - j0) - s) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := hα_lt ((n : ℤ) - j0); omega)]
      have ha1_eq : a1 = α ((n : ℤ) - j1) - s := by
        dsimp only [a1]
        have h1 : α ((n : ℤ) - j1) + (q - s) = q + (α ((n : ℤ) - j1) - s) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := hα_lt ((n : ℤ) - j1); omega)]
      have ha2_eq : a2 = α ((n : ℤ) - j2) - s := by
        dsimp only [a2]
        have h1 : α ((n : ℤ) - j2) + (q - s) = q + (α ((n : ℤ) - j2) - s) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := hα_lt ((n : ℤ) - j2); omega)]
      have ha3_eq : a3 = α ((n : ℤ) - j3) + (q - s) := by
        dsimp only [a3]; exact Nat.mod_eq_of_lt (by omega)
      have ha4_eq : a4 = α ((n : ℤ) - j4) + (q - s) := by
        dsimp only [a4]; exact Nat.mod_eq_of_lt (by omega)
      have h20 : a2 ≤ a0 := by
        have h0z : (n : ℤ) - j0 < ((a0 : ℤ) * 7 + 2 * q + 1) * r := by
          rw [ha0_eq]; simpa using h0'.2
        have h2z : ((a2 : ℤ) * 7 + 2 * q + 1) * r ≤ (n : ℤ) - q - j2 := by
          rw [ha2_eq]; simpa using h2'.2
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hq_pos : (0 : ℤ) < q := by exact_mod_cast hq.pos
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj20 : (0 : ℤ) ≤ j2 := by positivity
        have : (a2 : ℤ) ≤ a0 := by nlinarith only [h0z, h2z, hr_ge, hq_pos, hj06, hj20]
        exact_mod_cast this
      have h40 : 7 * a4 ≤ 7 * a0 + 3 * q := by
        have h0z : (n : ℤ) - j0 < ((a0 : ℤ) * 7 + 2 * q + 1) * r := by
          rw [ha0_eq]; simpa using h0'.2
        have h4z : ((α ((n : ℤ) - j4) : ℤ) * 7 + q) * r ≤ (n : ℤ) - j4 := by
          simpa using h4'.2
        have h7a4 : (a4 : ℤ) * 7 = (α ((n : ℤ) - j4) : ℤ) * 7 + 2 * q - 1 := by
          rw [ha4_eq]; rw [ht2] at hst; omega
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj40 : (0 : ℤ) ≤ j4 := by positivity
        have : 7 * (a4 : ℤ) ≤ 7 * (a0 : ℤ) + 3 * q := by nlinarith only [h0z, h4z, h7a4, hr_ge, hj06, hj40]
        exact_mod_cast this
      have h30 : 7 * a3 ≤ 7 * a0 + 4 * q := by
        have h0z : (n : ℤ) - j0 < ((a0 : ℤ) * 7 + 2 * q + 1) * r := by
          rw [ha0_eq]; simpa using h0'.2
        have h3z : ((α ((n : ℤ) - j3) : ℤ) * 7) * r ≤ (n : ℤ) - j3 := by
          simpa using h3'.2
        have h7a3 : (a3 : ℤ) * 7 = (α ((n : ℤ) - j3) : ℤ) * 7 + 2 * q - 1 := by
          rw [ha3_eq]; rw [ht2] at hst; omega
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj30 : (0 : ℤ) ≤ j3 := by positivity
        have : 7 * (a3 : ℤ) ≤ 7 * (a0 : ℤ) + 4 * q := by nlinarith only [h0z, h3z, h7a3, hr_ge, hj06, hj30]
        exact_mod_cast this
      have hph := phase_holds_general 3 4 (Or.inl rfl) (β n) (hβ_lt n) hj0 hj1 hj2 hj3 hj4
        (by rw [hβ_step n j0, ht2, hD5] at hβ0; omega)
        (by rw [hβ_step n j1, ht2, hD5] at hβ1; omega)
        (by rw [hβ_step n j2, ht2, hD5] at hβ2; omega)
        (by rw [hβ_step n j3, ht2, hD5] at hβ3; omega)
        (by rw [hβ_step n j4, ht2, hD5] at hβ4; omega)
      exact no_five_linear (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) hq11 hw
        (by rw [ha0_eq]; have := hα_lt ((n : ℤ) - j0); omega)
        (by rw [ha1_eq]; have := hα_lt ((n : ℤ) - j1); omega)
        (by rw [ha2_eq]; have := hα_lt ((n : ℤ) - j2); omega)
        (by rw [ha3_eq]; omega) (by rw [ha3_eq]; omega)
        (by rw [ha4_eq]; omega) (by rw [ha4_eq]; omega)
        h20 h40 h30
        (fun c1 c2 c3 c4 hc => by
          let pick : ℕ → ℕ × ℕ := fun k => match k with
            | 0 => (j0, a0) | 1 => (j1, a1) | 2 => (j2, a2) | 3 => (j3, a3) | _ => (j4, a4)
          have hpick : ∀ k, (pick k).2 = (α ((n : ℤ) - ((pick k).1 : ℤ)) + (q - s)) % q := by
            intro k; rcases k with _ | _ | _ | _ | _ <;> rfl
          change ((pick c1).2 + (pick c2).2) % q = ((pick c3).2 + (pick c4).2) % q
          rw [hpick c1, hpick c2, hpick c3, hpick c4]
          exact hα_lin (q - s) (pick c1).1 (pick c2).1 (pick c3).1 (pick c4).1 hc)
        hph
    · -- Case t = 5, D = 2, X = 2 (Spos ≤ 5 with T = {0, 1, 2, 3, 4})
      dsimp only at hX2 ht5 hD2
      by_contra hgt
      have hS5 : 5 ≤ Spos.card := by omega
      have hsub : Spos.image (fun j : ℕ => β ((n : ℤ) - j)) ⊆ ({0, 1, 2, 3, 4} : Finset ℕ) := by
        intro b hb
        obtain ⟨hb7, hcond⟩ := hmem_pos b hb
        rw [hX2, ht5, hD2] at hcond
        interval_cases b <;> (try exact absurd hcond (by decide)) <;> decide
      obtain ⟨j0, hj0, hβ0, hd0⟩ := hget_pos {0, 1, 2, 3, 4} hsub (by decide) hS5 0 (by decide)
      obtain ⟨j1, hj1, hβ1, hd1⟩ := hget_pos {0, 1, 2, 3, 4} hsub (by decide) hS5 1 (by decide)
      obtain ⟨j2, hj2, hβ2, hd2⟩ := hget_pos {0, 1, 2, 3, 4} hsub (by decide) hS5 2 (by decide)
      obtain ⟨j3, hj3, hβ3, hd3⟩ := hget_pos {0, 1, 2, 3, 4} hsub (by decide) hS5 3 (by decide)
      obtain ⟨j4, hj4, hβ4, hd4⟩ := hget_pos {0, 1, 2, 3, 4} hsub (by decide) hS5 4 (by decide)
      have hw : 7 * s ≤ 2 * q + 1 := by rw [ht5] at hst; omega
      have h0' : α ((n : ℤ) - j0) < s ∧ (n : ℤ) - q - j0 < (((α ((n : ℤ) - j0) * 7 + 2 * q : ℕ) : ℤ) * r) := by
        dsimp only [d] at hd0; rw [hb1 j0, hb2 j0, hβ0, ht5, hD2] at hd0
        by_cases ha : α ((n : ℤ) - j0) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j0) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd0
          split_ifs at hd0 with h1 h2 <;> try omega
          refine ⟨ha, ?_⟩; by_contra hle; exact h2 ⟨by decide, by simpa using le_of_not_gt hle⟩
        · have hge : s ≤ α ((n : ℤ) - j0) := by omega
          simp [ha, hge] at hd0
      have h1' : α ((n : ℤ) - j1) < s := by
        rcases hd_pos_cond j1 hj1 hd1 with ⟨hlt, _, _, _⟩ | ⟨_, hge, _, _⟩
        · exact hlt
        · rw [hβ1, ht5, hD2] at hge; omega
      have h2' : α ((n : ℤ) - j2) < s ∧ (((α ((n : ℤ) - j2) * 7 + 2 * q : ℕ) : ℤ) * r) ≤ (n : ℤ) - j2 := by
        dsimp only [d] at hd2; rw [hb1 j2, hb2 j2, hβ2, ht5, hD2] at hd2
        by_cases ha : α ((n : ℤ) - j2) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j2) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd2
          split_ifs at hd2 with h1 h2 <;> try omega
        · have hge : s ≤ α ((n : ℤ) - j2) := by omega
          simp [ha, hge] at hd2
      have h3' : s ≤ α ((n : ℤ) - j3) ∧ ((((α ((n : ℤ) - j3) - s) * 7 + 1 : ℕ) : ℤ) * r) ≤ (n : ℤ) - q - j3 := by
        dsimp only [d] at hd3; rw [hb1 j3, hb2 j3, hβ3, ht5, hD2] at hd3
        by_cases ha : α ((n : ℤ) - j3) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j3) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd3
          split_ifs at hd3 with h1 h2 <;> try omega
          exfalso; have := h1.2; push_cast at this; have hr_p : (0 : ℤ) < r := by exact_mod_cast hr.pos
          have hnn : (0 : ℤ) ≤ (α ((n : ℤ) - j3) : ℤ) * 7 := by positivity
          have hj0' : (0 : ℤ) ≤ j3 := by positivity
          nlinarith only [this, hn_lt3, hr_p, hnn, hj0']
        · have hge : s ≤ α ((n : ℤ) - j3) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd3
          split_ifs at hd3 with h1 h2 h3 <;> try omega
          exact ⟨hge, by simpa using h3.2⟩
      have h4' : s ≤ α ((n : ℤ) - j4) ∧ ((((α ((n : ℤ) - j4) - s) * 7 + q + 1 : ℕ) : ℤ) * r) ≤ (n : ℤ) - q - j4 := by
        dsimp only [d] at hd4; rw [hb1 j4, hb2 j4, hβ4, ht5, hD2] at hd4
        by_cases ha : α ((n : ℤ) - j4) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j4) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd4
          split_ifs at hd4 with h1 h2 <;> try omega
          exfalso; have := h1.2; push_cast at this; have hq_p : (0 : ℤ) < q := by exact_mod_cast hq.pos
          have hr_p : (0 : ℤ) < r := by exact_mod_cast hr.pos
          have hnn : (0 : ℤ) ≤ (α ((n : ℤ) - j4) : ℤ) * 7 := by positivity
          have hj0' : (0 : ℤ) ≤ j4 := by positivity
          nlinarith only [this, hn_lt3, hq_p, hr_p, hnn, hj0']
        · have hge : s ≤ α ((n : ℤ) - j4) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd4
          split_ifs at hd4 with h1 h2 h3 <;> try omega
          exact ⟨hge, by simpa using h3.2⟩
      let a0 := α ((n : ℤ) - j0)
      let a1 := α ((n : ℤ) - j1)
      let a2 := α ((n : ℤ) - j2)
      let a3 := α ((n : ℤ) - j3)
      let a4 := α ((n : ℤ) - j4)
      have h20 : a2 ≤ a0 := by
        have h0z : (n : ℤ) - q - j0 < ((a0 : ℤ) * 7 + 2 * q) * r := by simpa using h0'.2
        have h2z : ((a2 : ℤ) * 7 + 2 * q) * r ≤ (n : ℤ) - j2 := by simpa using h2'.2
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj20 : (0 : ℤ) ≤ j2 := by positivity
        have : (a2 : ℤ) ≤ a0 := by nlinarith only [h0z, h2z, h6r, hr_ge, hj06, hj20]
        exact_mod_cast this
      have h40 : 7 * a4 ≤ 7 * a0 + 3 * q := by
        have h0z : (n : ℤ) - q - j0 < ((a0 : ℤ) * 7 + 2 * q) * r := by simpa using h0'.2
        have h4z : (((a4 - s : ℕ) : ℤ) * 7 + q + 1) * r ≤ (n : ℤ) - q - j4 := by simpa using h4'.2
        have hsub : ((a4 - s : ℕ) : ℤ) * 7 + q + 1 = (a4 : ℤ) * 7 - q := by
          have h1 : (a4 - s : ℕ) * 7 + s * 7 = a4 * 7 := by rw [← Nat.add_mul, Nat.sub_add_cancel h4'.1]
          have h1z : ((a4 - s : ℕ) : ℤ) * 7 + (s : ℤ) * 7 = (a4 : ℤ) * 7 := by exact_mod_cast h1
          have hstz : (s : ℤ) * 7 + 5 * q = 7 * q + 1 := by rw [ht5] at hst; exact_mod_cast hst
          linarith
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj40 : (0 : ℤ) ≤ j4 := by positivity
        have : 7 * (a4 : ℤ) ≤ 7 * (a0 : ℤ) + 3 * q := by nlinarith only [h0z, h4z, hsub, hr_ge, hj06, hj40]
        exact_mod_cast this
      have h30 : 7 * a3 ≤ 7 * a0 + 4 * q := by
        have h0z : (n : ℤ) - q - j0 < ((a0 : ℤ) * 7 + 2 * q) * r := by simpa using h0'.2
        have h3z : (((a3 - s : ℕ) : ℤ) * 7 + 1) * r ≤ (n : ℤ) - q - j3 := by simpa using h3'.2
        have hsub : ((a3 - s : ℕ) : ℤ) * 7 + 1 = (a3 : ℤ) * 7 - 2 * q := by
          have h1 : (a3 - s : ℕ) * 7 + s * 7 = a3 * 7 := by rw [← Nat.add_mul, Nat.sub_add_cancel h3'.1]
          have h1z : ((a3 - s : ℕ) : ℤ) * 7 + (s : ℤ) * 7 = (a3 : ℤ) * 7 := by exact_mod_cast h1
          have hstz : (s : ℤ) * 7 + 5 * q = 7 * q + 1 := by rw [ht5] at hst; exact_mod_cast hst
          linarith
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj30 : (0 : ℤ) ≤ j3 := by positivity
        have : 7 * (a3 : ℤ) ≤ 7 * (a0 : ℤ) + 4 * q := by nlinarith only [h0z, h3z, hsub, hr_ge, hj06, hj30]
        exact_mod_cast this
      have hph := phase_holds_general 3 0 (Or.inl rfl) (β n) (hβ_lt n) hj0 hj1 hj2 hj3 hj4
        (by rw [hβ_step n j0, ht5, hD2] at hβ0; omega)
        (by rw [hβ_step n j1, ht5, hD2] at hβ1; omega)
        (by rw [hβ_step n j2, ht5, hD2] at hβ2; omega)
        (by rw [hβ_step n j3, ht5, hD2] at hβ3; omega)
        (by rw [hβ_step n j4, ht5, hD2] at hβ4; omega)
      exact no_five_linear hq11 hw h0'.1 h1' h2'.1 h3'.1 (hα_lt _) h4'.1 (hα_lt _) h20 h40 h30
        (fun c1 c2 c3 c4 hc => by
          let pick : ℕ → ℕ × ℕ := fun k => match k with
            | 0 => (j0, a0) | 1 => (j1, a1) | 2 => (j2, a2) | 3 => (j3, a3) | _ => (j4, a4)
          have hpick : ∀ k, (pick k).2 = (α ((n : ℤ) - ((pick k).1 : ℤ)) + 0) % q := by
            intro k; rcases k with _ | _ | _ | _ | _ <;> simp only [pick, a0, a1, a2, a3, a4, add_zero, Nat.mod_eq_of_lt (hα_lt _)]
          change ((pick c1).2 + (pick c2).2) % q = ((pick c3).2 + (pick c4).2) % q
          rw [hpick c1, hpick c2, hpick c3, hpick c4]
          exact hα_lin 0 (pick c1).1 (pick c2).1 (pick c3).1 (pick c4).1 hc)
        hph
  · rcases filter_neg_bound_all ⟨t, ht7⟩ ⟨D, hD7⟩ ⟨X, hX_lt⟩ ht1 hD1 with hle4 | ⟨hX2, ⟨ht2, hD2⟩ | ⟨ht5, hD5⟩⟩
    · exact le_trans hcard_filter_neg hle4
    · -- Case t = 2, D = 2, X = 2 (Sneg ≤ 5 with T = {2, 3, 4, 5, 6})
      dsimp only at hX2 ht2 hD2
      by_contra hgt
      have hS5 : 5 ≤ Sneg.card := by omega
      have hsub : Sneg.image (fun j : ℕ => β ((n : ℤ) - j)) ⊆ ({2, 3, 4, 5, 6} : Finset ℕ) := by
        intro b hb
        obtain ⟨hb7, hcond⟩ := hmem_neg b hb
        rw [hX2, ht2, hD2] at hcond
        interval_cases b <;> (try exact absurd hcond (by decide)) <;> decide
      obtain ⟨j0, hj0, hβ0, hd0⟩ := hget_neg {2, 3, 4, 5, 6} hsub (by decide) hS5 2 (by decide)
      obtain ⟨j1, hj1, hβ1, hd1⟩ := hget_neg {2, 3, 4, 5, 6} hsub (by decide) hS5 3 (by decide)
      obtain ⟨j2, hj2, hβ2, hd2⟩ := hget_neg {2, 3, 4, 5, 6} hsub (by decide) hS5 4 (by decide)
      obtain ⟨j3, hj3, hβ3, hd3⟩ := hget_neg {2, 3, 4, 5, 6} hsub (by decide) hS5 5 (by decide)
      obtain ⟨j4, hj4, hβ4, hd4⟩ := hget_neg {2, 3, 4, 5, 6} hsub (by decide) hS5 6 (by decide)
      let w := q - s
      have hw : 7 * w ≤ 2 * q + 1 := by rw [ht2] at hst; omega
      have h0' : s ≤ α ((n : ℤ) - j0) ∧ (n : ℤ) - q - j0 < ((((α ((n : ℤ) - j0) - s) * 7 + 2 * q + 1 : ℕ) : ℤ) * r) := by
        dsimp only [d] at hd0; rw [hb1 j0, hb2 j0, hβ0, ht2, hD2] at hd0
        by_cases ha : α ((n : ℤ) - j0) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j0) := by omega
          simp [ha, hnot] at hd0
        · have hge : s ≤ α ((n : ℤ) - j0) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd0
          split_ifs at hd0 with h1 h2 <;> try omega
          refine ⟨hge, ?_⟩; by_contra hle; exact h2 ⟨by decide, by simpa using le_of_not_gt hle⟩
      have h1' : s ≤ α ((n : ℤ) - j1) := by
        rcases hd_neg_cond j1 hj1 hd1 with ⟨_, hlt, _, _⟩ | ⟨hge, _, _, _⟩
        · rw [hβ1, ht2, hD2] at hlt; omega
        · exact hge
      have h2' : s ≤ α ((n : ℤ) - j2) ∧ ((((α ((n : ℤ) - j2) - s) * 7 + 2 * q + 1 : ℕ) : ℤ) * r) ≤ (n : ℤ) - j2 := by
        dsimp only [d] at hd2; rw [hb1 j2, hb2 j2, hβ2, ht2, hD2] at hd2
        by_cases ha : α ((n : ℤ) - j2) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j2) := by omega
          simp [ha, hnot] at hd2
        · have hge : s ≤ α ((n : ℤ) - j2) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd2
          split_ifs at hd2 with h1 h2 <;> try omega
          exact ⟨hge, by simpa using h1.2⟩
      have h3' : α ((n : ℤ) - j3) < s ∧ (((α ((n : ℤ) - j3) * 7 : ℕ) : ℤ) * r) ≤ (n : ℤ) - q - j3 := by
        dsimp only [d] at hd3; rw [hb1 j3, hb2 j3, hβ3, ht2, hD2] at hd3
        by_cases ha : α ((n : ℤ) - j3) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j3) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd3
          split_ifs at hd3 with h1 h2 h3 <;> try omega
          exact ⟨ha, by simpa using h3.2⟩
        · have hge : s ≤ α ((n : ℤ) - j3) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd3
          split_ifs at hd3 with h1 h2 <;> try omega
          exfalso; have := h1.2; push_cast at this; have hq_p : (0 : ℤ) < q := by exact_mod_cast hq.pos
          have hr_p : (0 : ℤ) < r := by exact_mod_cast hr.pos
          have hnn : (0 : ℤ) ≤ ((α ((n : ℤ) - j3) - s : ℕ) : ℤ) * 7 := by positivity
          have hj0' : (0 : ℤ) ≤ j3 := by positivity
          nlinarith only [this, hn_lt3, hq_p, hr_p, hnn, hj0']
      have h4' : α ((n : ℤ) - j4) < s ∧ (((α ((n : ℤ) - j4) * 7 + q : ℕ) : ℤ) * r) ≤ (n : ℤ) - q - j4 := by
        dsimp only [d] at hd4; rw [hb1 j4, hb2 j4, hβ4, ht2, hD2] at hd4
        by_cases ha : α ((n : ℤ) - j4) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j4) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd4
          split_ifs at hd4 with h1 h2 h3 <;> try omega
          exact ⟨ha, by simpa using h3.2⟩
        · have hge : s ≤ α ((n : ℤ) - j4) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd4
          split_ifs at hd4 with h1 h2 <;> try omega
          exfalso; have := h1.2; push_cast at this; have hq_p : (0 : ℤ) < q := by exact_mod_cast hq.pos
          have hr_p : (0 : ℤ) < r := by exact_mod_cast hr.pos
          have hnn : (0 : ℤ) ≤ ((α ((n : ℤ) - j4) - s : ℕ) : ℤ) * 7 := by positivity
          have hj0' : (0 : ℤ) ≤ j4 := by positivity
          nlinarith only [this, hn_lt3, hq_p, hr_p, hnn, hj0']
      let a0 := (α ((n : ℤ) - j0) + (q - s)) % q
      let a1 := (α ((n : ℤ) - j1) + (q - s)) % q
      let a2 := (α ((n : ℤ) - j2) + (q - s)) % q
      let a3 := (α ((n : ℤ) - j3) + (q - s)) % q
      let a4 := (α ((n : ℤ) - j4) + (q - s)) % q
      have ha0_eq : a0 = α ((n : ℤ) - j0) - s := by
        dsimp only [a0]
        have h1 : α ((n : ℤ) - j0) + (q - s) = q + (α ((n : ℤ) - j0) - s) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := hα_lt ((n : ℤ) - j0); omega)]
      have ha1_eq : a1 = α ((n : ℤ) - j1) - s := by
        dsimp only [a1]
        have h1 : α ((n : ℤ) - j1) + (q - s) = q + (α ((n : ℤ) - j1) - s) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := hα_lt ((n : ℤ) - j1); omega)]
      have ha2_eq : a2 = α ((n : ℤ) - j2) - s := by
        dsimp only [a2]
        have h1 : α ((n : ℤ) - j2) + (q - s) = q + (α ((n : ℤ) - j2) - s) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := hα_lt ((n : ℤ) - j2); omega)]
      have ha3_eq : a3 = α ((n : ℤ) - j3) + (q - s) := by
        dsimp only [a3]; exact Nat.mod_eq_of_lt (by omega)
      have ha4_eq : a4 = α ((n : ℤ) - j4) + (q - s) := by
        dsimp only [a4]; exact Nat.mod_eq_of_lt (by omega)
      have h20 : a2 ≤ a0 := by
        have h0z : (n : ℤ) - q - j0 < ((a0 : ℤ) * 7 + 2 * q + 1) * r := by
          rw [ha0_eq]; simpa using h0'.2
        have h2z : ((a2 : ℤ) * 7 + 2 * q + 1) * r ≤ (n : ℤ) - j2 := by
          rw [ha2_eq]; simpa using h2'.2
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj20 : (0 : ℤ) ≤ j2 := by positivity
        have : (a2 : ℤ) ≤ a0 := by nlinarith only [h0z, h2z, h6r, hr_ge, hj06, hj20]
        exact_mod_cast this
      have h40 : 7 * a4 ≤ 7 * a0 + 3 * q := by
        have h0z : (n : ℤ) - q - j0 < ((a0 : ℤ) * 7 + 2 * q + 1) * r := by
          rw [ha0_eq]; simpa using h0'.2
        have h4z : ((α ((n : ℤ) - j4) : ℤ) * 7 + q) * r ≤ (n : ℤ) - q - j4 := by
          simpa using h4'.2
        have h7a4 : (a4 : ℤ) * 7 = (α ((n : ℤ) - j4) : ℤ) * 7 + 2 * q - 1 := by
          rw [ha4_eq]; rw [ht2] at hst; omega
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj40 : (0 : ℤ) ≤ j4 := by positivity
        have : 7 * (a4 : ℤ) ≤ 7 * (a0 : ℤ) + 3 * q := by nlinarith only [h0z, h4z, h7a4, hr_ge, hj06, hj40]
        exact_mod_cast this
      have h30 : 7 * a3 ≤ 7 * a0 + 4 * q := by
        have h0z : (n : ℤ) - q - j0 < ((a0 : ℤ) * 7 + 2 * q + 1) * r := by
          rw [ha0_eq]; simpa using h0'.2
        have h3z : ((α ((n : ℤ) - j3) : ℤ) * 7) * r ≤ (n : ℤ) - q - j3 := by
          simpa using h3'.2
        have h7a3 : (a3 : ℤ) * 7 = (α ((n : ℤ) - j3) : ℤ) * 7 + 2 * q - 1 := by
          rw [ha3_eq]; rw [ht2] at hst; omega
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj30 : (0 : ℤ) ≤ j3 := by positivity
        have : 7 * (a3 : ℤ) ≤ 7 * (a0 : ℤ) + 4 * q := by nlinarith only [h0z, h3z, h7a3, hr_ge, hj06, hj30]
        exact_mod_cast this
      have hph := phase_holds_general 4 2 (Or.inr rfl) (β n) (hβ_lt n) hj0 hj1 hj2 hj3 hj4
        (by rw [hβ_step n j0, ht2, hD2] at hβ0; omega)
        (by rw [hβ_step n j1, ht2, hD2] at hβ1; omega)
        (by rw [hβ_step n j2, ht2, hD2] at hβ2; omega)
        (by rw [hβ_step n j3, ht2, hD2] at hβ3; omega)
        (by rw [hβ_step n j4, ht2, hD2] at hβ4; omega)
      exact no_five_linear (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) hq11 hw
        (by rw [ha0_eq]; have := hα_lt ((n : ℤ) - j0); omega)
        (by rw [ha1_eq]; have := hα_lt ((n : ℤ) - j1); omega)
        (by rw [ha2_eq]; have := hα_lt ((n : ℤ) - j2); omega)
        (by rw [ha3_eq]; omega) (by rw [ha3_eq]; omega)
        (by rw [ha4_eq]; omega) (by rw [ha4_eq]; omega)
        h20 h40 h30
        (fun c1 c2 c3 c4 hc => by
          let pick : ℕ → ℕ × ℕ := fun k => match k with
            | 0 => (j0, a0) | 1 => (j1, a1) | 2 => (j2, a2) | 3 => (j3, a3) | _ => (j4, a4)
          have hpick : ∀ k, (pick k).2 = (α ((n : ℤ) - ((pick k).1 : ℤ)) + (q - s)) % q := by
            intro k; rcases k with _ | _ | _ | _ | _ <;> rfl
          change ((pick c1).2 + (pick c2).2) % q = ((pick c3).2 + (pick c4).2) % q
          rw [hpick c1, hpick c2, hpick c3, hpick c4]
          exact hα_lin (q - s) (pick c1).1 (pick c2).1 (pick c3).1 (pick c4).1 hc)
        hph
    · -- Case t = 5, D = 5, X = 2 (Sneg ≤ 5 with T = {2, 3, 4, 5, 6})
      dsimp only at hX2 ht5 hD5
      by_contra hgt
      have hS5 : 5 ≤ Sneg.card := by omega
      have hsub : Sneg.image (fun j : ℕ => β ((n : ℤ) - j)) ⊆ ({2, 3, 4, 5, 6} : Finset ℕ) := by
        intro b hb
        obtain ⟨hb7, hcond⟩ := hmem_neg b hb
        rw [hX2, ht5, hD5] at hcond
        interval_cases b <;> (try exact absurd hcond (by decide)) <;> decide
      obtain ⟨j0, hj0, hβ0, hd0⟩ := hget_neg {2, 3, 4, 5, 6} hsub (by decide) hS5 2 (by decide)
      obtain ⟨j1, hj1, hβ1, hd1⟩ := hget_neg {2, 3, 4, 5, 6} hsub (by decide) hS5 3 (by decide)
      obtain ⟨j2, hj2, hβ2, hd2⟩ := hget_neg {2, 3, 4, 5, 6} hsub (by decide) hS5 4 (by decide)
      obtain ⟨j3, hj3, hβ3, hd3⟩ := hget_neg {2, 3, 4, 5, 6} hsub (by decide) hS5 5 (by decide)
      obtain ⟨j4, hj4, hβ4, hd4⟩ := hget_neg {2, 3, 4, 5, 6} hsub (by decide) hS5 6 (by decide)
      have hw : 7 * s ≤ 2 * q + 1 := by rw [ht5] at hst; omega
      have h0' : α ((n : ℤ) - j0) < s ∧ (n : ℤ) - j0 < (((α ((n : ℤ) - j0) * 7 + 2 * q : ℕ) : ℤ) * r) := by
        dsimp only [d] at hd0; rw [hb1 j0, hb2 j0, hβ0, ht5, hD5] at hd0
        by_cases ha : α ((n : ℤ) - j0) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j0) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd0
          split_ifs at hd0 with h1 h2 <;> try omega
        · simp [ha] at hd0
      have h1' : α ((n : ℤ) - j1) < s := by
        rcases hd_neg_cond j1 hj1 hd1 with ⟨hlt, _, _, _⟩ | ⟨_, hge, _, _⟩
        · exact hlt
        · rw [hβ1, ht5] at hge; omega
      have h2' : α ((n : ℤ) - j2) < s ∧ (((α ((n : ℤ) - j2) * 7 + 2 * q : ℕ) : ℤ) * r) ≤ (n : ℤ) - q - j2 := by
        dsimp only [d] at hd2; rw [hb1 j2, hb2 j2, hβ2, ht5, hD5] at hd2
        by_cases ha : α ((n : ℤ) - j2) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j2) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd2
          split_ifs at hd2 with h1 h2 h3 <;> try omega
          exact ⟨ha, by simpa using h3.2⟩
        · simp [ha] at hd2
      have h3' : s ≤ α ((n : ℤ) - j3) ∧ ((((α ((n : ℤ) - j3) - s) * 7 + 1 : ℕ) : ℤ) * r) ≤ (n : ℤ) - j3 := by
        dsimp only [d] at hd3; rw [hb1 j3, hb2 j3, hβ3, ht5, hD5] at hd3
        by_cases ha : α ((n : ℤ) - j3) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j3) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd3
          split_ifs at hd3 with h1 h2 h3 <;> try omega
          exfalso; have := h3.2; push_cast at this; have hq_p : (0 : ℤ) < q := by exact_mod_cast hq.pos
          have hr_p : (0 : ℤ) < r := by exact_mod_cast hr.pos
          have hnn : (0 : ℤ) ≤ (α ((n : ℤ) - j3) : ℤ) * 7 := by positivity
          have hj0' : (0 : ℤ) ≤ j3 := by positivity
          nlinarith only [this, hn_lt3, hq_p, hr_p, hnn, hj0']
        · have hge : s ≤ α ((n : ℤ) - j3) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd3
          split_ifs at hd3 with h1 h2 h3 <;> try omega
          exact ⟨hge, by simpa using h1.2⟩
      have h4' : s ≤ α ((n : ℤ) - j4) ∧ ((((α ((n : ℤ) - j4) - s) * 7 + q + 1 : ℕ) : ℤ) * r) ≤ (n : ℤ) - j4 := by
        dsimp only [d] at hd4; rw [hb1 j4, hb2 j4, hβ4, ht5, hD5] at hd4
        by_cases ha : α ((n : ℤ) - j4) < s
        · have hnot : ¬ s ≤ α ((n : ℤ) - j4) := by omega
          simp only [ha, hnot, true_and, false_and, ite_false] at hd4
          split_ifs at hd4 with h1 h2 h3 <;> try omega
          exfalso; have := h3.2; push_cast at this; have hq_p : (0 : ℤ) < q := by exact_mod_cast hq.pos
          have hr_p : (0 : ℤ) < r := by exact_mod_cast hr.pos
          have hnn : (0 : ℤ) ≤ (α ((n : ℤ) - j4) : ℤ) * 7 := by positivity
          have hj0' : (0 : ℤ) ≤ j4 := by positivity
          nlinarith only [this, hn_lt3, hq_p, hr_p, hnn, hj0']
        · have hge : s ≤ α ((n : ℤ) - j4) := by omega
          simp only [ha, hge, true_and, false_and, ite_false] at hd4
          split_ifs at hd4 with h1 h2 h3 <;> try omega
          exact ⟨hge, by simpa using h1.2⟩
      let a0 := α ((n : ℤ) - j0)
      let a1 := α ((n : ℤ) - j1)
      let a2 := α ((n : ℤ) - j2)
      let a3 := α ((n : ℤ) - j3)
      let a4 := α ((n : ℤ) - j4)
      have h20 : a2 ≤ a0 := by
        have h0z : (n : ℤ) - j0 < ((a0 : ℤ) * 7 + 2 * q) * r := by simpa using h0'.2
        have h2z : ((a2 : ℤ) * 7 + 2 * q) * r ≤ (n : ℤ) - q - j2 := by simpa using h2'.2
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hq_pos : (0 : ℤ) < q := by positivity
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj20 : (0 : ℤ) ≤ j2 := by positivity
        have : (a2 : ℤ) ≤ a0 := by nlinarith only [h0z, h2z, hr_ge, hq_pos, hj06, hj20]
        exact_mod_cast this
      have h40 : 7 * a4 ≤ 7 * a0 + 3 * q := by
        have h0z : (n : ℤ) - j0 < ((a0 : ℤ) * 7 + 2 * q) * r := by simpa using h0'.2
        have h4z : (((a4 - s : ℕ) : ℤ) * 7 + q + 1) * r ≤ (n : ℤ) - j4 := by simpa using h4'.2
        have hsub : ((a4 - s : ℕ) : ℤ) * 7 + q + 1 = (a4 : ℤ) * 7 - q := by
          have h1 : (a4 - s : ℕ) * 7 + s * 7 = a4 * 7 := by rw [← Nat.add_mul, Nat.sub_add_cancel h4'.1]
          have h1z : ((a4 - s : ℕ) : ℤ) * 7 + (s : ℤ) * 7 = (a4 : ℤ) * 7 := by exact_mod_cast h1
          have hstz : (s : ℤ) * 7 + 5 * q = 7 * q + 1 := by rw [ht5] at hst; exact_mod_cast hst
          linarith
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj40 : (0 : ℤ) ≤ j4 := by positivity
        have : 7 * (a4 : ℤ) ≤ 7 * (a0 : ℤ) + 3 * q := by nlinarith only [h0z, h4z, hsub, hr_ge, hj06, hj40]
        exact_mod_cast this
      have h30 : 7 * a3 ≤ 7 * a0 + 4 * q := by
        have h0z : (n : ℤ) - j0 < ((a0 : ℤ) * 7 + 2 * q) * r := by simpa using h0'.2
        have h3z : (((a3 - s : ℕ) : ℤ) * 7 + 1) * r ≤ (n : ℤ) - j3 := by simpa using h3'.2
        have hsub : ((a3 - s : ℕ) : ℤ) * 7 + 1 = (a3 : ℤ) * 7 - 2 * q := by
          have h1 : (a3 - s : ℕ) * 7 + s * 7 = a3 * 7 := by rw [← Nat.add_mul, Nat.sub_add_cancel h3'.1]
          have h1z : ((a3 - s : ℕ) : ℤ) * 7 + (s : ℤ) * 7 = (a3 : ℤ) * 7 := by exact_mod_cast h1
          have hstz : (s : ℤ) * 7 + 5 * q = 7 * q + 1 := by rw [ht5] at hst; exact_mod_cast hst
          linarith
        have hr_ge : (11 : ℤ) ≤ r := by exact_mod_cast (show 11 ≤ r by omega)
        have hj06 : (j0 : ℤ) ≤ 6 := by exact_mod_cast (show j0 ≤ 6 by omega)
        have hj30 : (0 : ℤ) ≤ j3 := by positivity
        have : 7 * (a3 : ℤ) ≤ 7 * (a0 : ℤ) + 4 * q := by nlinarith only [h0z, h3z, hsub, hr_ge, hj06, hj30]
        exact_mod_cast this
      have hph := phase_holds_general 4 2 (Or.inr rfl) (β n) (hβ_lt n) hj0 hj1 hj2 hj3 hj4
        (by rw [hβ_step n j0, ht5, hD5] at hβ0; omega)
        (by rw [hβ_step n j1, ht5, hD5] at hβ1; omega)
        (by rw [hβ_step n j2, ht5, hD5] at hβ2; omega)
        (by rw [hβ_step n j3, ht5, hD5] at hβ3; omega)
        (by rw [hβ_step n j4, ht5, hD5] at hβ4; omega)
      exact no_five_linear hq11 hw h0'.1 h1' h2'.1 h3'.1 (hα_lt _) h4'.1 (hα_lt _) h20 h40 h30
        (fun c1 c2 c3 c4 hc => by
          let pick : ℕ → ℕ × ℕ := fun k => match k with
            | 0 => (j0, a0) | 1 => (j1, a1) | 2 => (j2, a2) | 3 => (j3, a3) | _ => (j4, a4)
          have hpick : ∀ k, (pick k).2 = (α ((n : ℤ) - ((pick k).1 : ℤ)) + 0) % q := by
            intro k; rcases k with _ | _ | _ | _ | _ <;> simp only [pick, a0, a1, a2, a3, a4, add_zero, Nat.mod_eq_of_lt (hα_lt _)]
          change ((pick c1).2 + (pick c2).2) % q = ((pick c3).2 + (pick c4).2) % q
          rw [hpick c1, hpick c2, hpick c3, hpick c4]
          exact hα_lin 0 (pick c1).1 (pick c2).1 (pick c3).1 (pick c4).1 hc)
        hph

private lemma coeff_expand_abs_le {d : ℕ} (hd : 0 < d) (P : ℤ[X]) (M : ℤ)
    (hM : 0 ≤ M) (hP : ∀ k, |P.coeff k| ≤ M) (i : ℕ) :
    |(expand ℤ d P).coeff i| ≤ M := by
  rw [coeff_expand hd]
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    rw [Nat.mul_div_cancel_left k hd]
    exact hP k
  · simpa using hM

end SisterBeiterP7

theorem OMA.solution : OMA.R_wp_sister_beiter_conjecture_R1.H2 := by
  intro q r hq hr h7q hqr i
  have hp : Nat.Prime 7 := by decide
  by_cases hq7 : q = 7
  · subst hq7
    by_cases hr7 : r = 7
    · subst hr7
      have h1 : cyclotomic (7 * 7 * 7) ℤ = expand ℤ 7 (cyclotomic (7 * 7) ℤ) :=
        (cyclotomic_expand_eq_cyclotomic hp (dvd_mul_left 7 7) ℤ).symm
      have h2 : cyclotomic (7 * 7) ℤ = expand ℤ 7 (cyclotomic 7 ℤ) :=
        (cyclotomic_expand_eq_cyclotomic hp (dvd_refl 7) ℤ).symm
      rw [h1, h2]
      refine SisterBeiterP7.coeff_expand_abs_le hp.pos _ 4 (by norm_num) (fun k => ?_) i
      refine SisterBeiterP7.coeff_expand_abs_le hp.pos _ 4 (by norm_num) (fun j => ?_) k
      have : Fact (Nat.Prime 7) := ⟨hp⟩
      rw [cyclotomic_prime, finsetSum_coeff]
      simp only [coeff_X_pow]
      by_cases hj : j < 7
      · rw [Finset.sum_eq_single j]
        · norm_num
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro b hb; rw [Finset.mem_range] at hb; simp [show j ≠ b by omega]
    · have h7r : 7 ≠ r := Ne.symm hr7
      have h1 : cyclotomic (7 * 7 * r) ℤ = expand ℤ 7 (cyclotomic (7 * r) ℤ) := by
        rw [show 7 * 7 * r = 7 * r * 7 by ring]
        exact (cyclotomic_expand_eq_cyclotomic hp (dvd_mul_right 7 r) ℤ).symm
      rw [h1]
      refine SisterBeiterP7.coeff_expand_abs_le hp.pos _ 4 (by norm_num) (fun k => ?_) i
      exact le_trans (SisterBeiterP7.coeff_cyclotomic_pq_abs_le_one hp hr h7r k) (by norm_num)
  · by_cases hqr_eq : q = r
    · subst hqr_eq
      have h7ne : 7 ≠ q := Ne.symm hq7
      have h1 : cyclotomic (7 * q * q) ℤ = expand ℤ q (cyclotomic (7 * q) ℤ) :=
        (cyclotomic_expand_eq_cyclotomic hq (dvd_mul_left q 7) ℤ).symm
      rw [h1]
      refine SisterBeiterP7.coeff_expand_abs_le hq.pos _ 4 (by norm_num) (fun k => ?_) i
      exact le_trans (SisterBeiterP7.coeff_cyclotomic_pq_abs_le_one hp hq h7ne k) (by norm_num)
    · have h7q_lt : 7 < q := lt_of_le_of_ne h7q (Ne.symm hq7)
      have hqr_lt : q < r := lt_of_le_of_ne hqr hqr_eq
      have hdeg : (cyclotomic (7 * q * r) ℤ).natDegree = 6 * (q - 1) * (r - 1) := by
        rw [natDegree_cyclotomic]
        have hcop1 : Nat.Coprime 7 q := (hp.coprime_iff_not_dvd).mpr fun hd =>
          h7q_lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
        have hcop2 : Nat.Coprime (7 * q) r :=
          Nat.Coprime.mul_left
            ((hp.coprime_iff_not_dvd).mpr fun hd => (lt_trans h7q_lt hqr_lt).ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd))
            ((hq.coprime_iff_not_dvd).mpr fun hd => hqr_lt.ne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd))
        rw [Nat.totient_mul hcop2, Nat.totient_mul hcop1, Nat.totient_prime hp,
            Nat.totient_prime hq, Nat.totient_prime hr]
      by_cases hgt : 6 * (q - 1) * (r - 1) < i
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; norm_num
      · by_cases hhalf : i ≤ 3 * (q - 1) * (r - 1)
        · exact SisterBeiterP7.distinct_primes_bound hq hr h7q_lt hqr_lt i hhalf
        · -- Use palindromic symmetry!
          have hrev7 : (cyclotomic 7 ℤ).reverse = cyclotomic 7 ℤ :=
            SisterBeiterP7.reverse_cyclotomic_prime hp
          have hrev7q : (cyclotomic (7 * q) ℤ).reverse = cyclotomic (7 * q) ℤ :=
            SisterBeiterP7.reverse_cyclotomic_mul_prime hp.pos hq
              (fun hd => h7q_lt.ne' ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)) hrev7
          have hrev7qr : (cyclotomic (7 * q * r) ℤ).reverse = cyclotomic (7 * q * r) ℤ :=
            SisterBeiterP7.reverse_cyclotomic_mul_prime (mul_pos hp.pos hq.pos) hr
              (fun hd => by
                rcases hr.dvd_mul.mp hd with h | h
                · exact (lt_trans h7q_lt hqr_lt).ne' ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
                · exact hqr_lt.ne' ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)) hrev7q
          have hci : (cyclotomic (7 * q * r) ℤ).coeff i =
              (cyclotomic (7 * q * r) ℤ).coeff (6 * (q - 1) * (r - 1) - i) := by
            have h1 := congrArg (fun f : ℤ[X] => f.coeff i) hrev7qr.symm
            rw [coeff_reverse, hdeg, revAt_le (by omega)] at h1
            exact h1
          rw [hci]
          have h6eq : 6 * (q - 1) * (r - 1) = 2 * (3 * (q - 1) * (r - 1)) := by ring
          exact SisterBeiterP7.distinct_primes_bound hq hr h7q_lt hqr_lt (6 * (q - 1) * (r - 1) - i) (by omega)
