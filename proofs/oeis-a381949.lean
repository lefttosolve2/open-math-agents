import OMAStatements.S_oeis_a381949
import Mathlib

-- Problem: OEIS A381949 (smallest non-perfect-power k > 1 with congruence speed of k^n equal to n)
-- Credit: @scott-cmd11
-- Note: Uses the 2-adic / 5-adic LTE + Hensel-root comparison approach (aligned with notes #579079 @GunungApi, #579123 @NOELOO6).

namespace OMA.P_oeis_a381949

open OMA.S_oeis_a381949

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Part 1: Elementary 2-adic and 5-adic Lifting-the-Exponent (LTE) -/

private lemma geom_sum_odd_mod_two {a u : ℕ} (ha : Odd a) (hu : Odd u) :
    Odd (∑ i ∈ Finset.range u, a ^ i) := by
  have h1 : ∀ i, a ^ i % 2 = 1 := fun i => by
    have : Odd (a ^ i) := ha.pow
    exact Nat.odd_iff.mp this
  rw [Nat.odd_iff, Finset.sum_nat_mod]
  have hsum : ∑ i ∈ Finset.range u, a ^ i % 2 = u := by
    calc ∑ i ∈ Finset.range u, a ^ i % 2
        = ∑ _i ∈ Finset.range u, 1 := Finset.sum_congr rfl fun i _ => h1 i
      _ = u := by simp
  rw [hsum]
  exact Nat.odd_iff.mp hu

private lemma pow_sub_one_eq_mul_geom_sum (a u : ℕ) (ha : 1 ≤ a) :
    a ^ u - 1 = (a - 1) * ∑ i ∈ Finset.range u, a ^ i := by
  zify [ha, Nat.one_le_pow u a ha]
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
    ring

private lemma v2_pow_odd_sub_one {a u : ℕ} (ha : 1 < a) (ha_odd : Odd a) (hu : Odd u) :
    padicValNat 2 (a ^ u - 1) = padicValNat 2 (a - 1) := by
  rw [pow_sub_one_eq_mul_geom_sum a u (by omega)]
  have hsum_odd : Odd (∑ i ∈ Finset.range u, a ^ i) := geom_sum_odd_mod_two ha_odd hu
  have hsum_ne : ∑ i ∈ Finset.range u, a ^ i ≠ 0 := by
    intro h0; rw [h0] at hsum_odd; exact Nat.not_odd_zero hsum_odd
  have hndvd : ¬ 2 ∣ ∑ i ∈ Finset.range u, a ^ i := by
    intro hd; exact (Nat.not_even_iff_odd.mpr hsum_odd) (even_iff_two_dvd.mpr hd)
  rw [padicValNat.mul (by omega) hsum_ne, padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

private lemma v2_pow_two_pow_sub_one {a : ℕ} (ha : 1 < a) (h4 : 4 ∣ a - 1) (r : ℕ) :
    padicValNat 2 (a ^ (2 ^ r) - 1) = padicValNat 2 (a - 1) + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : a ^ (2 ^ (r + 1)) - 1 = (a ^ (2 ^ r) - 1) * (a ^ (2 ^ r) + 1) := by
      have hge : 1 ≤ a ^ (2 ^ r) := Nat.one_le_pow _ _ (by omega)
      zify [hge, Nat.one_le_pow (2 ^ (r + 1)) a (by omega)]
      rw [pow_succ, pow_mul]
      ring
    have h4pow : 4 ∣ a ^ (2 ^ r) - 1 := by
      have hd : a - 1 ∣ a ^ (2 ^ r) - 1 := Nat.sub_one_dvd_pow_sub_one a (2 ^ r)
      exact dvd_trans h4 hd
    have hne1 : a ^ (2 ^ r) - 1 ≠ 0 := by
      have : 1 < a ^ (2 ^ r) := one_lt_pow₀ ha (by positivity)
      omega
    have hne2 : a ^ (2 ^ r) + 1 ≠ 0 := by omega
    have hv2_plus : padicValNat 2 (a ^ (2 ^ r) + 1) = 1 := by
      obtain ⟨q, hq⟩ := h4pow
      have hge : 1 ≤ a ^ (2 ^ r) := Nat.one_le_pow _ _ (by omega)
      have heq : a ^ (2 ^ r) + 1 = 2 * (2 * q + 1) := by omega
      rw [heq, padicValNat.mul (by decide) (by omega), padicValNat.self (by decide)]
      have hnd : ¬ 2 ∣ 2 * q + 1 := by omega
      rw [padicValNat.eq_zero_of_not_dvd hnd, add_zero]
    rw [hpow, padicValNat.mul hne1 hne2, ih, hv2_plus]
    omega

private lemma v2_pow_sub_one_even {m d : ℕ} (hm : 1 < m) (hm_odd : Odd m)
    (hd_pos : 0 < d) (hd_even : Even d) :
    padicValNat 2 (m ^ d - 1) = padicValNat 2 (m ^ 2 - 1) + padicValNat 2 d - 1 := by
  obtain ⟨k, hk⟩ := hd_even
  have hk_pos : 0 < k := by omega
  have hd_eq : d = 2 * k := by omega
  set r := padicValNat 2 k
  have h2r_dvd : 2 ^ r ∣ k := pow_padicValNat_dvd
  obtain ⟨u, hu_eq⟩ := h2r_dvd
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    by_contra h
    have h2u : 2 ∣ u := by omega
    obtain ⟨u', rfl⟩ := h2u
    have hpow_dvd : 2 ^ (r + 1) ∣ k := ⟨u', by rw [hu_eq, pow_succ]; ring⟩
    have hle : r + 1 ≤ padicValNat 2 k := (padicValNat_dvd_iff_le hk_pos.ne').mp hpow_dvd
    omega
  have hm2_gt : 1 < m ^ 2 := by nlinarith
  have hm2_odd : Odd (m ^ 2) := hm_odd.pow
  have h4 : 4 ∣ m ^ 2 - 1 := by
    obtain ⟨t, rfl⟩ := hm_odd
    refine ⟨t * (t + 1), ?_⟩
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    omega
  have hd_val : padicValNat 2 d = r + 1 := by
    rw [hd_eq, padicValNat.mul (by decide) hk_pos.ne', padicValNat.self (by decide)]
    omega
  rw [hd_val, hd_eq, hu_eq, show m ^ (2 * (2 ^ r * u)) = ((m ^ 2) ^ (2 ^ r)) ^ u by
    rw [← pow_mul, ← pow_mul]]
  have ha_gt : 1 < (m ^ 2) ^ (2 ^ r) := one_lt_pow₀ hm2_gt (by positivity)
  have ha_odd : Odd ((m ^ 2) ^ (2 ^ r)) := hm2_odd.pow
  rw [v2_pow_odd_sub_one ha_gt ha_odd hu_odd, v2_pow_two_pow_sub_one hm2_gt h4 r]
  simp

private lemma geom_sum_five_mod_five {a u : ℕ} (h5 : 5 ∣ a - 1) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.range u, a ^ i) % 5 = u % 5 := by
  have ha5 : a % 5 = 1 := by omega
  have h1 : ∀ i, a ^ i % 5 = 1 := fun i => by
    rw [Nat.pow_mod, ha5, one_pow]; decide
  rw [Finset.sum_nat_mod]
  have h2 : ∑ i ∈ Finset.range u, a ^ i % 5 = u := by
    calc ∑ i ∈ Finset.range u, a ^ i % 5
        = ∑ _i ∈ Finset.range u, 1 := Finset.sum_congr rfl fun i _ => h1 i
      _ = u := by simp
  rw [h2]

private lemma v5_pow_coprime_sub_one {a u : ℕ} (ha : 1 < a) (h5 : 5 ∣ a - 1)
    (hu : 0 < u) (hu5 : ¬ 5 ∣ u) :
    padicValNat 5 (a ^ u - 1) = padicValNat 5 (a - 1) := by
  rw [pow_sub_one_eq_mul_geom_sum a u (by omega)]
  have hmod := geom_sum_five_mod_five (u := u) h5 (by omega)
  have hndvd : ¬ 5 ∣ ∑ i ∈ Finset.range u, a ^ i := by
    intro hd
    have h0 : (∑ i ∈ Finset.range u, a ^ i) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [h0] at hmod
    exact hu5 (Nat.dvd_of_mod_eq_zero hmod.symm)
  have hne : ∑ i ∈ Finset.range u, a ^ i ≠ 0 := by
    intro h0; rw [h0] at hndvd; exact hndvd (dvd_zero 5)
  rw [padicValNat.mul (by omega) hne, padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

private lemma v5_pow_five_pow_sub_one {a : ℕ} (ha : 1 < a) (h5 : 5 ∣ a - 1) (r : ℕ) :
    padicValNat 5 (a ^ (5 ^ r) - 1) = padicValNat 5 (a - 1) + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    set b := a ^ (5 ^ r)
    have hb_gt : 1 < b := one_lt_pow₀ ha (by positivity)
    have h5b : 5 ∣ b - 1 := dvd_trans h5 (Nat.sub_one_dvd_pow_sub_one a (5 ^ r))
    have hpow : a ^ (5 ^ (r + 1)) - 1 = (b - 1) * (1 + b + b ^ 2 + b ^ 3 + b ^ 4) := by
      zify [le_of_lt hb_gt, Nat.one_le_pow (5 ^ (r + 1)) a (by omega)]
      have : (a : ℤ) ^ (5 ^ (r + 1)) = (b : ℤ) ^ 5 := by
        dsimp [b]; push_cast; rw [← pow_mul, ← pow_succ]
      rw [this]
      ring
    have hv5_fac : padicValNat 5 (1 + b + b ^ 2 + b ^ 3 + b ^ 4) = 1 := by
      obtain ⟨q, hq⟩ := h5b
      have hb_eq : b = 1 + 5 * q := by omega
      have hexp : 1 + b + b ^ 2 + b ^ 3 + b ^ 4 =
          5 * (1 + 5 * (2 * q + 10 * q ^ 2 + 25 * q ^ 3 + 25 * q ^ 4)) := by
        rw [hb_eq]; ring
      rw [hexp, padicValNat.mul (by decide) (by positivity), padicValNat.self (by decide)]
      have hnd : ¬ 5 ∣ 1 + 5 * (2 * q + 10 * q ^ 2 + 25 * q ^ 3 + 25 * q ^ 4) := by omega
      rw [padicValNat.eq_zero_of_not_dvd hnd, add_zero]
    rw [hpow, padicValNat.mul (by omega) (by positivity), ih, hv5_fac]
    omega

private lemma v5_pow_sub_one_of_five_dvd {a d : ℕ} (ha : 1 < a) (h5 : 5 ∣ a - 1) (hd : 0 < d) :
    padicValNat 5 (a ^ d - 1) = padicValNat 5 (a - 1) + padicValNat 5 d := by
  set r := padicValNat 5 d
  have h5r : 5 ^ r ∣ d := pow_padicValNat_dvd
  obtain ⟨u, hu_eq⟩ := h5r
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · simp at hu_eq; omega
    · exact h
  have hu5 : ¬ 5 ∣ u := by
    intro hd5
    obtain ⟨u', rfl⟩ := hd5
    have hpow_dvd : 5 ^ (r + 1) ∣ d := ⟨u', by rw [hu_eq, pow_succ]; ring⟩
    have hle : r + 1 ≤ padicValNat 5 d := (padicValNat_dvd_iff_le hd.ne').mp hpow_dvd
    omega
  rw [hu_eq, pow_mul]
  have hb_gt : 1 < a ^ (5 ^ r) := one_lt_pow₀ ha (by positivity)
  have h5b : 5 ∣ a ^ (5 ^ r) - 1 := dvd_trans h5 (Nat.sub_one_dvd_pow_sub_one a (5 ^ r))
  rw [v5_pow_coprime_sub_one hb_gt h5b hu_pos hu5, v5_pow_five_pow_sub_one ha h5 r]

private lemma five_dvd_pow_four_sub_one {m : ℕ} (hm : ¬ 5 ∣ m) : 5 ∣ m ^ 4 - 1 := by
  have hm_pos : 1 ≤ m := by
    by_contra h; push_neg at h
    have : m = 0 := by omega
    subst this; exact hm (dvd_zero 5)
  have hmod : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
    have : m % 5 ≠ 0 := fun h => hm (Nat.dvd_of_mod_eq_zero h)
    omega
  have hpow : m ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    rcases hmod with h | h | h | h <;> rw [h] <;> decide
  have hge : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m hm_pos
  omega

private lemma v5_pow_sub_one_le {m d : ℕ} (hm : 1 < m) (hm5 : ¬ 5 ∣ m) (hd : 0 < d) :
    padicValNat 5 (m ^ d - 1) ≤ padicValNat 5 (m ^ 4 - 1) + padicValNat 5 d := by
  have hdvd : m ^ d - 1 ∣ (m ^ 4) ^ d - 1 := by
    rw [← pow_mul, mul_comm 4 d, pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one (m ^ d) 4
  have hm4 : 1 < m ^ 4 := one_lt_pow₀ hm (by decide)
  have hne : (m ^ 4) ^ d - 1 ≠ 0 := by
    have : 1 < (m ^ 4) ^ d := one_lt_pow₀ hm4 hd.ne'
    omega
  have hle_dvd : padicValNat 5 (m ^ d - 1) ≤ padicValNat 5 ((m ^ 4) ^ d - 1) :=
    (padicValNat_dvd_iff_le hne).mp (dvd_trans pow_padicValNat_dvd hdvd)
  calc padicValNat 5 (m ^ d - 1)
      ≤ padicValNat 5 ((m ^ 4) ^ d - 1) := hle_dvd
    _ = padicValNat 5 (m ^ 4 - 1) + padicValNat 5 d :=
        v5_pow_sub_one_of_five_dvd hm4 (five_dvd_pow_four_sub_one hm5) hd

/-! ### Part 2: Tetration properties and constant congruence speed -/

private lemma tet_pos {m : ℕ} (hm : 1 < m) (b : ℕ) : 0 < tet m b := by
  cases b with
  | zero => simp [tet]
  | succ b => exact pow_pos (by omega) _

private lemma tet_strictMono {m : ℕ} (hm : 1 < m) (b : ℕ) : tet m b < tet m (b + 1) := by
  induction b with
  | zero => simpa [tet] using hm
  | succ b ih =>
    dsimp [tet]
    exact Nat.pow_lt_pow_right hm ih

private lemma tet_odd {m : ℕ} (hm : Odd m) (b : ℕ) : Odd (tet m b) := by
  cases b with
  | zero => exact ⟨0, rfl⟩
  | succ b => exact hm.pow

private lemma tet_sub_eq {m : ℕ} (hm : 1 < m) (b : ℕ) :
    tet m (b + 2) - tet m (b + 1) = m ^ tet m b * (m ^ (tet m (b + 1) - tet m b) - 1) := by
  have hlt := tet_strictMono hm b
  have h1 : tet m (b + 1) = tet m b + (tet m (b + 1) - tet m b) := by omega
  change m ^ tet m (b + 1) - m ^ tet m b = _
  conv_lhs => rw [h1, pow_add]
  rw [Nat.mul_sub_left_distrib, mul_one]

private lemma two_pow_le_tet {m : ℕ} (hm : 2 ≤ m) (b : ℕ) : 2 ^ b ≤ tet m b := by
  induction b with
  | zero => simp [tet]
  | succ b ih =>
    dsimp [tet]
    calc 2 ^ (b + 1) ≤ 2 ^ (2 ^ b) := Nat.pow_le_pow_right (by decide) (by
          clear ih; induction b with
          | zero => decide
          | succ b ihb =>
            have : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
            rw [pow_succ]; omega)
      _ ≤ 2 ^ tet m b := Nat.pow_le_pow_right (by decide) ih
      _ ≤ m ^ tet m b := Nat.pow_le_pow_left hm _

private lemma linear_le_two_pow (c d t : ℕ) : c + t * d ≤ 2 ^ (c + d + 2 + t) := by
  induction t with
  | zero =>
    simp only [zero_mul, add_zero]
    calc c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ 2 ^ (c + d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  | succ t ih =>
    have hd : d ≤ 2 ^ (c + d + 2 + t) :=
      calc d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ 2 ^ (c + d + 2 + t) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show c + d + 2 + (t + 1) = (c + d + 2 + t) + 1 by omega, pow_succ]
    calc c + (t + 1) * d = (c + t * d) + d := by ring
      _ ≤ 2 ^ (c + d + 2 + t) + 2 ^ (c + d + 2 + t) := Nat.add_le_add ih hd
      _ = 2 ^ (c + d + 2 + t) * 2 := by ring

private lemma hasSpeed_of_odd_mul_five {m : ℕ} (hm : 1 < m) (hm_odd : Odd m) (hm5 : 5 ∣ m) :
    HasSpeed m (padicValNat 2 (m ^ 2 - 1) - 1) := by
  refine ⟨?_, ?_⟩
  · intro h10
    have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 10) h10
    exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2)
  · set V := padicValNat 2 (m ^ 2 - 1) - 1
    have hv2_step : ∀ b : ℕ, 1 ≤ b →
        padicValNat 2 (tet m (b + 2) - tet m (b + 1)) =
          padicValNat 2 (tet m (b + 1) - tet m b) + V := by
      intro b hb
      rw [tet_sub_eq hm b]
      have hnd2 : ¬ 2 ∣ m ^ tet m b := by
        intro h2
        exact (Nat.not_even_iff_odd.mpr hm_odd.pow) (even_iff_two_dvd.mpr h2)
      have hd_pos : 0 < tet m (b + 1) - tet m b := by have := tet_strictMono hm b; omega
      have hd_even : Even (tet m (b + 1) - tet m b) := by
        have h1 := Nat.odd_iff.mp (tet_odd hm_odd (b + 1))
        have h2 := Nat.odd_iff.mp (tet_odd hm_odd b)
        have hlt := tet_strictMono hm b
        rw [even_iff_two_dvd]; omega
      have hne1 : m ^ tet m b ≠ 0 := pow_ne_zero _ (by omega)
      have hne2 : m ^ (tet m (b + 1) - tet m b) - 1 ≠ 0 := by
        have : 1 < m ^ (tet m (b + 1) - tet m b) := one_lt_pow₀ hm hd_pos.ne'
        omega
      rw [padicValNat.mul hne1 hne2, padicValNat.eq_zero_of_not_dvd hnd2, zero_add,
        v2_pow_sub_one_even hm hm_odd hd_pos hd_even]
      have hv2_ge : 1 ≤ padicValNat 2 (m ^ 2 - 1) := by
        have h2 : 2 ∣ m ^ 2 - 1 := by
          have hodd2 : Odd (m ^ 2) := hm_odd.pow
          have := Nat.odd_iff.mp hodd2
          have : 1 ≤ m ^ 2 := by nlinarith
          omega
        exact one_le_padicValNat_of_dvd (Nat.sub_ne_zero_of_lt (by nlinarith : 1 < m ^ 2)) h2
      omega
    set A := padicValNat 2 (tet m 2 - tet m 1)
    have hv2_lin : ∀ t : ℕ, padicValNat 2 (tet m (t + 2) - tet m (t + 1)) = A + t * V := by
      intro t
      induction t with
      | zero => simp [A]
      | succ t ih =>
        rw [hv2_step (t + 1) (by omega), ih]
        ring
    have hv5_ge : ∀ b : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ padicValNat 5 (tet m (b + 1) - tet m b) := by
      intro b hb
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [Nat.add_sub_cancel, tet_sub_eq hm b']
      have hd_pos : 0 < tet m (b' + 1) - tet m b' := by have := tet_strictMono hm b'; omega
      have hne1 : m ^ tet m b' ≠ 0 := pow_ne_zero _ (by omega)
      have hne2 : m ^ (tet m (b' + 1) - tet m b') - 1 ≠ 0 := by
        have : 1 < m ^ (tet m (b' + 1) - tet m b') := one_lt_pow₀ hm hd_pos.ne'
        omega
      have hv5_pow : ∀ k : ℕ, padicValNat 5 (m ^ k) = k * padicValNat 5 m := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, padicValNat.mul (pow_ne_zero _ (by omega)) (by omega), ih]
          ring
      rw [padicValNat.mul hne1 hne2, hv5_pow]
      have hv5m : 1 ≤ padicValNat 5 m := one_le_padicValNat_of_dvd (by omega) hm5
      calc 2 ^ b' ≤ tet m b' := two_pow_le_tet (by omega) b'
        _ ≤ tet m b' * padicValNat 5 m := Nat.le_mul_of_pos_right _ hv5m
        _ ≤ _ := Nat.le_add_right _ _
    have hsq_le_pow : ∀ x : ℕ, 5 ≤ x → x * (x + 1) ≤ 2 ^ x := by
      intro x hx
      induction x, hx using Nat.le_induction with
      | base => decide
      | succ y hy ih =>
        rw [pow_succ]
        nlinarith
    refine ⟨A + V + 6, fun b hb => ?_⟩
    have hmin_eq : ∀ c : ℕ, A + V + 6 ≤ c →
        nu10 (tet m (c + 1) - tet m c) = padicValNat 2 (tet m (c + 1) - tet m c) := by
      intro c hc
      unfold nu10
      apply min_eq_left
      have h1 : padicValNat 2 (tet m (c + 1) - tet m c) = A + (c - 1) * V := by
        have := hv2_lin (c - 1)
        simpa [show c - 1 + 2 = c + 1 by omega, show c - 1 + 1 = c by omega] using this
      rw [h1]
      have hle_pow : A + (c - 1) * V ≤ 2 ^ (c - 1) := by
        have hA : A ≤ c - 1 := by omega
        have hV : V ≤ c - 1 := by omega
        have h1' : A + (c - 1) * V ≤ (c - 1) * ((c - 1) + 1) := by nlinarith
        exact h1'.trans (hsq_le_pow (c - 1) (by omega))
      exact hle_pow.trans (hv5_ge c (by omega))
    rw [hmin_eq (b + 1) (by omega), hmin_eq b hb]
    exact hv2_step b (by omega)

/-! ### Part 3: Lower bound for bases coprime to 5 -/

private lemma five_pow_dvd_of_hasSpeed_coprime {k n : ℕ} (hk : 1 < k) (hn : 1 ≤ n)
    (hk5 : ¬ 5 ∣ k) (hsp : HasSpeed (k ^ n) n) :
    5 ^ (n - padicValNat 5 n) ∣ k ^ 4 - 1 := by
  set m := k ^ n
  have hm : 1 < m := one_lt_pow₀ hk (by omega)
  have hm5 : ¬ 5 ∣ m := fun hd => hk5 (Nat.Prime.dvd_of_dvd_pow (by decide) hd)
  obtain ⟨_, B, hB⟩ := hsp
  have hnu_lin : ∀ t : ℕ,
      nu10 (tet m (B + t + 1) - tet m (B + t)) = nu10 (tet m (B + 1) - tet m B) + t * n := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := hB (B + t) (by omega)
      rw [show B + (t + 1) + 1 = B + t + 2 by omega, show B + (t + 1) = B + t + 1 by omega,
        hstep, ih]
      ring
  have hv5_ub : ∀ t : ℕ,
      padicValNat 5 (tet m (B + t + 1) - tet m (B + t)) ≤
        padicValNat 5 (tet m (B + 1) - tet m B) + t * padicValNat 5 (m ^ 4 - 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show B + (t + 1) + 1 = B + t + 2 by omega, show B + (t + 1) = B + t + 1 by omega,
        tet_sub_eq hm (B + t)]
      have hd_pos : 0 < tet m (B + t + 1) - tet m (B + t) := by
        have := tet_strictMono hm (B + t); omega
      have hne1 : m ^ tet m (B + t) ≠ 0 := pow_ne_zero _ (by omega)
      have hne2 : m ^ (tet m (B + t + 1) - tet m (B + t)) - 1 ≠ 0 := by
        have : 1 < m ^ (tet m (B + t + 1) - tet m (B + t)) := one_lt_pow₀ hm hd_pos.ne'
        omega
      have hnd5 : ¬ 5 ∣ m ^ tet m (B + t) := fun hd =>
        hm5 (Nat.Prime.dvd_of_dvd_pow (by decide) hd)
      rw [padicValNat.mul hne1 hne2, padicValNat.eq_zero_of_not_dvd hnd5, zero_add]
      have hle := v5_pow_sub_one_le hm hm5 hd_pos
      calc padicValNat 5 (m ^ (tet m (B + t + 1) - tet m (B + t)) - 1)
          ≤ padicValNat 5 (m ^ 4 - 1) + padicValNat 5 (tet m (B + t + 1) - tet m (B + t)) := hle
        _ ≤ padicValNat 5 (m ^ 4 - 1) +
              (padicValNat 5 (tet m (B + 1) - tet m B) + t * padicValNat 5 (m ^ 4 - 1)) :=
            Nat.add_le_add_left ih _
        _ = padicValNat 5 (tet m (B + 1) - tet m B) + (t + 1) * padicValNat 5 (m ^ 4 - 1) := by
            ring
  have hn_le : n ≤ padicValNat 5 (m ^ 4 - 1) := by
    by_contra hlt
    push_neg at hlt
    set t := padicValNat 5 (tet m (B + 1) - tet m B) + 1
    have h1 : t * n ≤ nu10 (tet m (B + t + 1) - tet m (B + t)) := by
      rw [hnu_lin t]; omega
    have h2 : nu10 (tet m (B + t + 1) - tet m (B + t)) ≤
        padicValNat 5 (tet m (B + t + 1) - tet m (B + t)) := min_le_right _ _
    have h3 := hv5_ub t
    have h4 : t * (padicValNat 5 (m ^ 4 - 1) + 1) ≤ t * n := Nat.mul_le_mul_left t hlt
    have ht : t = padicValNat 5 (tet m (B + 1) - tet m B) + 1 := rfl
    nlinarith
  have hm4 : padicValNat 5 (m ^ 4 - 1) = padicValNat 5 (k ^ 4 - 1) + padicValNat 5 n := by
    have heq : m ^ 4 = (k ^ 4) ^ n := by dsimp [m]; rw [← pow_mul, ← pow_mul, mul_comm]
    rw [heq]
    exact v5_pow_sub_one_of_five_dvd (one_lt_pow₀ hk (by decide)) (five_dvd_pow_four_sub_one hk5) (by omega)
  have hle_val : n - padicValNat 5 n ≤ padicValNat 5 (k ^ 4 - 1) := by omega
  have hne : k ^ 4 - 1 ≠ 0 := by
    have : 1 < k ^ 4 := one_lt_pow₀ hk (by decide)
    omega
  exact (padicValNat_dvd_iff_le hne).mpr hle_val

private lemma five_pow_dvd_factor {k e : ℕ} (hk : 1 < k) (hdvd : 5 ^ e ∣ k ^ 4 - 1) :
    5 ^ e ∣ k - 1 ∨ 5 ^ e ∣ k + 1 ∨ 5 ^ e ∣ k ^ 2 + 1 := by
  have hfac : k ^ 4 - 1 = (k - 1) * (k + 1) * (k ^ 2 + 1) := by
    zify [le_of_lt hk, Nat.one_le_pow 4 k (by omega)]
    ring
  rw [hfac] at hdvd
  have hcop12 : Nat.Coprime (k - 1) (k + 1) ∨ ¬ 5 ∣ k - 1 ∨ ¬ 5 ∣ k + 1 := by
    by_cases h1 : 5 ∣ k - 1
    · right; right; omega
    · right; left; exact h1
  -- Direct prime-power divisibility: since 5 can divide at most one of k-1, k+1, k^2+1!
  by_cases h1 : 5 ∣ k - 1
  · left
    have hc2 : Nat.Coprime (5 ^ e) ((k + 1) * (k ^ 2 + 1)) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
      intro hd
      rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h2 | h3
      · omega
      · have hmod : k % 5 = 1 := by omega
        have : (k ^ 2 + 1) % 5 = 2 := by rw [Nat.add_mod, Nat.pow_mod, hmod]
        have := Nat.mod_eq_zero_of_dvd h3; omega
    exact hc2.dvd_of_dvd_mul_right (by simpa [mul_assoc] using hdvd)
  · by_cases h2 : 5 ∣ k + 1
    · right; left
      have hc1 : Nat.Coprime (5 ^ e) ((k - 1) * (k ^ 2 + 1)) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
        intro hd
        rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h' | h3
        · exact h1 h'
        · have hmod : k % 5 = 4 := by omega
          have : (k ^ 2 + 1) % 5 = 2 := by rw [Nat.add_mod, Nat.pow_mod, hmod]
          have := Nat.mod_eq_zero_of_dvd h3; omega
      have hdvd' : 5 ^ e ∣ (k + 1) * ((k - 1) * (k ^ 2 + 1)) := by
        simpa [mul_left_comm, mul_assoc] using hdvd
      exact hc1.dvd_of_dvd_mul_right hdvd'
    · right; right
      have hc3 : Nat.Coprime (5 ^ e) ((k - 1) * (k + 1)) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
        intro hd
        rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h' | h'
        · exact h1 h'
        · exact h2 h'
      exact hc3.dvd_of_dvd_mul_left hdvd

private lemma five_pow_le_sq_add_one {k e : ℕ} (hk : 1 < k) (hdvd : 5 ^ e ∣ k ^ 4 - 1) :
    5 ^ e ≤ k ^ 2 + 1 := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  rcases five_pow_dvd_factor hk hdvd with h1 | h2 | h3
  · have := Nat.le_of_dvd (by omega) h1; omega
  · have := Nat.le_of_dvd (by omega) h2; omega
  · exact Nat.le_of_dvd (by positivity) h3

private lemma lower_bound_of_hensel_root {k e r : ℕ} (hk : 1 < k) (he : 1 ≤ e)
    (hr : 5 ^ e ∣ r ^ 2 + 1) (hrlt : r < 5 ^ e) (hdvd : 5 ^ e ∣ k ^ 4 - 1) :
    min r (5 ^ e - r) ≤ k := by
  have hr_pos : 0 < r := by
    by_contra h; push_neg at h
    have : r = 0 := by omega
    subst this
    have : 5 ^ e ≤ 1 := Nat.le_of_dvd (by decide) hr
    have : 5 ≤ 5 ^ e := le_trans (by decide : 5 ≤ 5 ^ 1) (Nat.pow_le_pow_right (by decide) he)
    omega
  rcases five_pow_dvd_factor hk hdvd with h1 | h2 | h3
  · have := Nat.le_of_dvd (by omega) h1; omega
  · have := Nat.le_of_dvd (by omega) h2; omega
  · -- `5^e ∣ k^2 + 1` and `5^e ∣ r^2 + 1`, so in ℤ, `5^e ∣ (k - r) * (k + r)`
    have hdiff : ((5 ^ e : ℕ) : ℤ) ∣ ((k : ℤ) - (r : ℤ)) * ((k : ℤ) + (r : ℤ)) := by
      have h1z : ((5 ^ e : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 + 1 := by exact_mod_cast h3
      have h2z : ((5 ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + 1 := by exact_mod_cast hr
      rw [show ((k : ℤ) - (r : ℤ)) * ((k : ℤ) + (r : ℤ)) =
        ((k : ℤ) ^ 2 + 1) - ((r : ℤ) ^ 2 + 1) by ring]
      exact dvd_sub h1z h2z
    have hr5 : ¬ 5 ∣ r := by
      intro hd5
      have h5e : 5 ∣ r ^ 2 + 1 := dvd_trans (dvd_pow_self 5 (by omega)) hr
      have h5r2 : 5 ∣ r ^ 2 := dvd_trans hd5 (dvd_pow_self r (by decide))
      have : 5 ∣ 1 := (Nat.dvd_add_right h5r2).mp h5e
      omega
    -- Either `5 ∤ (k - r)` or `5 ∤ (k + r)` because `(k + r) - (k - r) = 2 * r` is not div by 5!
    have hsplit : ((5 ^ e : ℕ) : ℤ) ∣ ((k : ℤ) - (r : ℤ)) ∨
        ((5 ^ e : ℕ) : ℤ) ∣ ((k : ℤ) + (r : ℤ)) := by
      by_cases h5sub : (5 : ℤ) ∣ (k : ℤ) - (r : ℤ)
      · left
        have hnd : ¬ (5 : ℤ) ∣ (k : ℤ) + (r : ℤ) := by
          intro h5add
          have h2r : (5 : ℤ) ∣ 2 * (r : ℤ) := by
            rw [show 2 * (r : ℤ) = ((k : ℤ) + (r : ℤ)) - ((k : ℤ) - (r : ℤ)) by ring]
            exact dvd_sub h5add h5sub
          have h5r : (5 : ℤ) ∣ (r : ℤ) := by
            have hcop : IsCoprime (5 : ℤ) 2 := by decide
            exact hcop.dvd_of_dvd_mul_left h2r
          exact hr5 (Int.natCast_dvd_natCast.mp h5r)
        have hcop : IsCoprime ((5 ^ e : ℕ) : ℤ) ((k : ℤ) + (r : ℤ)) := by
          push_cast
          apply IsCoprime.pow_left
          exact (Prime.coprime_iff_not_dvd (Int.prime_iff_natAbs_prime.mpr (by decide))).mpr hnd
        exact hcop.dvd_of_dvd_mul_right hdiff
      · right
        have hcop : IsCoprime ((5 ^ e : ℕ) : ℤ) ((k : ℤ) - (r : ℤ)) := by
          push_cast
          apply IsCoprime.pow_left
          exact (Prime.coprime_iff_not_dvd (Int.prime_iff_natAbs_prime.mpr (by decide))).mpr h5sub
        exact hcop.dvd_of_dvd_mul_left hdiff
    have h5e_pos : (0 : ℤ) < (5 ^ e : ℕ) := by positivity
    have hrltz : (r : ℤ) < (5 ^ e : ℕ) := by exact_mod_cast hrlt
    rcases hsplit with hsub | hadd
    · rcases hsub with ⟨q, hq⟩
      have hq_nonneg : 0 ≤ q := by
        by_contra hqneg
        have hqle : q ≤ -1 := by omega
        have : ((5 ^ e : ℕ) : ℤ) * q ≤ -((5 ^ e : ℕ) : ℤ) := by nlinarith
        linarith
      have : (r : ℤ) ≤ (k : ℤ) := by nlinarith
      have : r ≤ k := by exact_mod_cast this
      omega
    · rcases hadd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra hqle
        have : q ≤ 0 := by omega
        have : ((5 ^ e : ℕ) : ℤ) * q ≤ 0 := by nlinarith
        linarith
      have hle_z : ((5 ^ e : ℕ) : ℤ) ≤ (k : ℤ) + (r : ℤ) := by nlinarith
      have hle_n : 5 ^ e ≤ k + r := by exact_mod_cast hle_z
      omega

/-! ### Part 4: Constructing a non-perfect-power odd multiple of 5 with speed `n` -/

private lemma not_isPerfectPower_of_v5_eq_one {K : ℕ} (hK : 0 < K)
    (h5 : 5 ∣ K) (h25 : ¬ 25 ∣ K) : ¬ IsPerfectPower K := by
  rintro ⟨j, e, he, hje⟩
  have hj_pos : 0 < j := by
    by_contra h; push_neg at h
    have : j = 0 := by omega
    subst this; rw [zero_pow (by omega)] at hje; omega
  have h5j : 5 ∣ j := Nat.Prime.dvd_of_dvd_pow (by decide) (hje ▸ h5)
  have h25j : 25 ∣ j ^ e := by
    calc 25 = 5 ^ 2 := by decide
      _ ∣ 5 ^ e := pow_dvd_pow 5 he
      _ ∣ j ^ e := pow_dvd_pow_of_dvd h5j e
  exact h25 (hje ▸ h25j)

private lemma candidate_valid {n K : ℕ} (hn : 1 ≤ n) (hK : 1 < K) (hK_odd : Odd K)
    (h5 : 5 ∣ K) (h25 : ¬ 25 ∣ K)
    (hv2 : padicValNat 2 (K ^ 2 - 1) + padicValNat 2 n - 1 = n) :
    1 < K ∧ ¬ IsPerfectPower K ∧ HasSpeed (K ^ n) n := by
  refine ⟨hK, not_isPerfectPower_of_v5_eq_one (by omega) h5 h25, ?_⟩
  have hKn_gt : 1 < K ^ n := one_lt_pow₀ hK (by omega)
  have hKn_odd : Odd (K ^ n) := hK_odd.pow
  have hKn5 : 5 ∣ K ^ n := dvd_trans h5 (dvd_pow_self K (by omega))
  have hsp := hasSpeed_of_odd_mul_five hKn_gt hKn_odd hKn5
  have hv2_eq : padicValNat 2 ((K ^ n) ^ 2 - 1) - 1 = n := by
    rw [← pow_mul, mul_comm n 2]
    rw [v2_pow_sub_one_even hK hK_odd (by omega) ⟨n, by omega⟩]
    rw [padicValNat.mul (by decide) (by omega), padicValNat.self (by decide)]
    omega
  rwa [hv2_eq] at hsp

private lemma exists_candidate_odd_mul_five {n : ℕ} (hn : 3 ≤ n) :
    ∃ K : ℕ, 1 < K ∧ ¬ IsPerfectPower K ∧ HasSpeed (K ^ n) n ∧
      K ≤ 20 * 2 ^ (n - padicValNat 2 n) := by
  set s := n - padicValNat 2 n
  have hs_ge2 : 2 ≤ s := by
    have hpow : 2 ^ padicValNat 2 n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hv_le : padicValNat 2 n ≤ n := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hpow
    have hstrict : n < 2 ^ (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      clear hpow hv_le
      induction m with
      | zero => decide
      | succ m ih => rw [show m + 1 + 3 - 1 = (m + 3 - 1) + 1 by omega, pow_succ]; omega
    have hlt : padicValNat 2 n + 2 ≤ n := by
      by_contra h
      have hge : n - 1 ≤ padicValNat 2 n := by omega
      have h1 : 2 ^ (n - 1) ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by decide) hge
      omega
    omega
  -- Pick odd c ∈ {1, 3, 5, 7, 9} with 5 ∣ 1 + c * 2^s; if 25 ∣ that, replace c by c + 10 ≤ 19!
  have hex_c : ∃ c : ℕ, Odd c ∧ c ≤ 19 ∧ 5 ∣ 1 + c * 2 ^ s ∧ ¬ 25 ∣ 1 + c * 2 ^ s := by
    have h2s5 : ¬ 5 ∣ 2 ^ s := fun hd => by
      have : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) hd; omega
    have hmod5 : 2 ^ s % 5 = 1 ∨ 2 ^ s % 5 = 2 ∨ 2 ^ s % 5 = 3 ∨ 2 ^ s % 5 = 4 := by
      have : 2 ^ s % 5 ≠ 0 := fun h => h2s5 (Nat.dvd_of_mod_eq_zero h); omega
    have hex0 : ∃ c0 : ℕ, Odd c0 ∧ c0 ≤ 9 ∧ 5 ∣ 1 + c0 * 2 ^ s := by
      rcases hmod5 with h | h | h | h
      · exact ⟨9, ⟨4, rfl⟩, by decide, by omega⟩
      · exact ⟨7, ⟨3, rfl⟩, by decide, by omega⟩
      · exact ⟨3, ⟨1, rfl⟩, by decide, by omega⟩
      · exact ⟨1, ⟨0, rfl⟩, by decide, by omega⟩
    obtain ⟨c0, hc0_odd, hc0_le, h5⟩ := hex0
    by_cases h25 : 25 ∣ 1 + c0 * 2 ^ s
    · refine ⟨c0 + 10, hc0_odd.add_even ⟨5, rfl⟩, by omega, ?_, ?_⟩
      · have : 1 + (c0 + 10) * 2 ^ s = (1 + c0 * 2 ^ s) + 5 * (2 * 2 ^ s) := by ring
        rw [this]; exact dvd_add h5 (dvd_mul_right 5 _)
      · intro h25'
        have hdiff : 25 ∣ 10 * 2 ^ s := by
          have : 1 + (c0 + 10) * 2 ^ s = (1 + c0 * 2 ^ s) + 10 * 2 ^ s := by ring
          rw [this] at h25'
          exact (Nat.dvd_add_right h25).mp h25'
        have h5' : 5 ∣ 2 * 2 ^ s := by
          obtain ⟨q, hq⟩ := hdiff
          exact ⟨q, by omega⟩
        rcases (Nat.Prime.dvd_mul (by decide)).mp h5' with h2 | h2s
        · omega
        · exact h2s5 h2s
    · exact ⟨c0, hc0_odd, by omega, h5, h25⟩
  obtain ⟨c, hc_odd, hc_le, h5, h25⟩ := hex_c
  set K := 1 + c * 2 ^ s
  have hK_gt : 1 < K := by
    have : 1 ≤ c := by obtain ⟨t, rfl⟩ := hc_odd; omega
    have : 4 ≤ 2 ^ s := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs_ge2)
    dsimp [K]; nlinarith
  have hK_odd : Odd K := by
    have h4 : 2 ∣ 2 ^ s := dvd_trans (dvd_pow_self 2 (by omega)) dvd_rfl
    obtain ⟨t, ht⟩ := h4
    exact ⟨c * t, by dsimp [K]; rw [ht]; ring⟩
  have hv2_K2 : padicValNat 2 (K ^ 2 - 1) = s + 1 := by
    have hfac : K ^ 2 - 1 = (K - 1) * (K + 1) := by
      zify [le_of_lt hK_gt, Nat.one_le_pow 2 K (by omega)]; ring
    have hKm1 : K - 1 = c * 2 ^ s := by dsimp [K]; omega
    have hKp1 : K + 1 = 2 * (1 + c * 2 ^ (s - 1)) := by
      have : 2 ^ s = 2 * 2 ^ (s - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      dsimp [K]; rw [this]; ring
    have hndc : ¬ 2 ∣ c := fun h => (Nat.not_even_iff_odd.mpr hc_odd) (even_iff_two_dvd.mpr h)
    have hndp : ¬ 2 ∣ 1 + c * 2 ^ (s - 1) := by
      have h2 : 2 ∣ 2 ^ (s - 1) := dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := h2
      rw [ht, mul_left_comm]; omega
    have hc_ne : c ≠ 0 := by obtain ⟨t, rfl⟩ := hc_odd; omega
    rw [hfac, hKm1, hKp1, padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul hc_ne (by positivity), padicValNat.eq_zero_of_not_dvd hndc, zero_add,
      padicValNat.prime_pow, padicValNat.mul (by decide) (by positivity),
      padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd hndp, add_zero]
  have hv2_le_n : padicValNat 2 n ≤ n :=
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
  have hvalid := candidate_valid (n := n) (K := K) (by omega) hK_gt hK_odd h5 h25 (by
    rw [hv2_K2, add_right_comm, Nat.add_sub_cancel]
    exact Nat.sub_add_cancel hv2_le_n)
  refine ⟨K, hvalid.1, hvalid.2.1, hvalid.2.2, ?_⟩
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by decide)
  dsimp [K]; nlinarith

/-! ### Part 5: Large-n bound (`n ≥ 44`) and explicit small cases (`3 ≤ n ≤ 43`) -/

private lemma large_n_bound (n : ℕ) (hn : 44 ≤ n) :
    n * (400 * 4 ^ n + 1) < 5 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 1) * (400 * 4 ^ (m + 1) + 1) ≤ 5 * (m * (400 * 4 ^ m + 1)) := by
      rw [pow_succ]
      nlinarith [Nat.one_le_pow m 4 (by decide)]
    rw [show 5 ^ (m + 1) = 5 * 5 ^ m by rw [pow_succ']]
    omega

private lemma contradiction_of_small_sqrt {n k K : ℕ} (hn : 1 ≤ n) (hk : 1 < k) (hk5 : ¬ 5 ∣ k)
    (hk_sp : HasSpeed (k ^ n) n)
    (hK_valid : 1 < K ∧ ¬ IsPerfectPower K ∧ HasSpeed (K ^ n) n)
    (hle : k ≤ K)
    (hineq : K ^ 2 + 1 < 5 ^ (n - padicValNat 5 n)) : False := by
  have hdvd := five_pow_dvd_of_hasSpeed_coprime hk hn hk5 hk_sp
  have hlb := five_pow_le_sq_add_one hk hdvd
  nlinarith

private lemma contradiction_of_small_root {n k K r : ℕ} (hn : 1 ≤ n) (hk : 1 < k) (hk5 : ¬ 5 ∣ k)
    (hk_sp : HasSpeed (k ^ n) n)
    (hK_valid : 1 < K ∧ ¬ IsPerfectPower K ∧ HasSpeed (K ^ n) n)
    (hle : k ≤ K)
    (he : 1 ≤ n - padicValNat 5 n)
    (hr : 5 ^ (n - padicValNat 5 n) ∣ r ^ 2 + 1)
    (hrlt : r < 5 ^ (n - padicValNat 5 n))
    (hKlt : K < min r (5 ^ (n - padicValNat 5 n) - r)) : False := by
  have hdvd := five_pow_dvd_of_hasSpeed_coprime hk hn hk5 hk_sp
  have hlb := lower_bound_of_hensel_root hk he hr hrlt hdvd
  omega

private lemma v2_of_eq {n v q : ℕ} (hq : ¬ 2 ∣ q) (h : n = 2 ^ v * q) (hq0 : q ≠ 0) :
    padicValNat 2 n = v := by
  rw [h, padicValNat.mul (by positivity) hq0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hq, add_zero]

private lemma v5_of_eq {n v q : ℕ} (hq : ¬ 5 ∣ q) (h : n = 5 ^ v * q) (hq0 : q ≠ 0) :
    padicValNat 5 n = v := by
  rw [h, padicValNat.mul (by positivity) hq0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hq, add_zero]

private lemma by_generic_bound {n v2 q2 v5 q5 k : ℕ}
    (hn : 3 ≤ n) (hq2 : ¬ 2 ∣ q2) (h2eq : n = 2 ^ v2 * q2) (hq20 : q2 ≠ 0)
    (hq5 : ¬ 5 ∣ q5) (h5eq : n = 5 ^ v5 * q5) (hq50 : q5 ≠ 0)
    (hineq : (20 * 2 ^ (n - v2)) ^ 2 + 1 < 5 ^ (n - v5))
    (hk_gt : 1 < k) (hk5 : ¬ 5 ∣ k) (hk_sp : HasSpeed (k ^ n) n)
    (hk_le : ∀ K, 1 < K ∧ ¬ IsPerfectPower K ∧ HasSpeed (K ^ n) n → k ≤ K) : False := by
  obtain ⟨K, hK1, hK2, hK3, hKbound⟩ := exists_candidate_odd_mul_five hn
  rw [v2_of_eq hq2 h2eq hq20] at hKbound
  have hle := hk_le K ⟨hK1, hK2, hK3⟩
  have hKsq : K ^ 2 + 1 < 5 ^ (n - padicValNat 5 n) := by
    rw [v5_of_eq hq5 h5eq hq50]
    nlinarith
  exact contradiction_of_small_sqrt (by omega) hk_gt hk5 hk_sp ⟨hK1, hK2, hK3⟩ hle hKsq

private lemma by_small_sqrt {n K v2n q2n v2K q2K v5 q5 k : ℕ}
    (hn : 1 ≤ n) (hK : 1 < K) (hK_odd : Odd K) (h5 : 5 ∣ K) (h25 : ¬ 25 ∣ K)
    (hq2n : ¬ 2 ∣ q2n) (h2neq : n = 2 ^ v2n * q2n) (hq2n0 : q2n ≠ 0)
    (hq2K : ¬ 2 ∣ q2K) (h2Keq : K ^ 2 - 1 = 2 ^ v2K * q2K) (hq2K0 : q2K ≠ 0)
    (hv2eq : v2K + v2n - 1 = n)
    (hq5 : ¬ 5 ∣ q5) (h5eq : n = 5 ^ v5 * q5) (hq50 : q5 ≠ 0)
    (hineq : K ^ 2 + 1 < 5 ^ (n - v5))
    (hk_gt : 1 < k) (hk5 : ¬ 5 ∣ k) (hk_sp : HasSpeed (k ^ n) n)
    (hk_le : ∀ K', 1 < K' ∧ ¬ IsPerfectPower K' ∧ HasSpeed (K' ^ n) n → k ≤ K') : False := by
  have hvalid := candidate_valid hn hK hK_odd h5 h25 (by
    rw [v2_of_eq hq2K h2Keq hq2K0, v2_of_eq hq2n h2neq hq2n0]; exact hv2eq)
  have hle := hk_le K hvalid
  have hKsq : K ^ 2 + 1 < 5 ^ (n - padicValNat 5 n) := by
    rw [v5_of_eq hq5 h5eq hq50]; exact hineq
  exact contradiction_of_small_sqrt hn hk_gt hk5 hk_sp hvalid hle hKsq

private lemma by_small_root {n K r v2n q2n v2K q2K v5 q5 k : ℕ}
    (hn : 1 ≤ n) (hK : 1 < K) (hK_odd : Odd K) (h5 : 5 ∣ K) (h25 : ¬ 25 ∣ K)
    (hq2n : ¬ 2 ∣ q2n) (h2neq : n = 2 ^ v2n * q2n) (hq2n0 : q2n ≠ 0)
    (hq2K : ¬ 2 ∣ q2K) (h2Keq : K ^ 2 - 1 = 2 ^ v2K * q2K) (hq2K0 : q2K ≠ 0)
    (hv2eq : v2K + v2n - 1 = n)
    (hq5 : ¬ 5 ∣ q5) (h5eq : n = 5 ^ v5 * q5) (hq50 : q5 ≠ 0)
    (he : 1 ≤ n - v5) (hr : 5 ^ (n - v5) ∣ r ^ 2 + 1)
    (hrlt : r < 5 ^ (n - v5)) (hKlt : K < min r (5 ^ (n - v5) - r))
    (hk_gt : 1 < k) (hk5 : ¬ 5 ∣ k) (hk_sp : HasSpeed (k ^ n) n)
    (hk_le : ∀ K', 1 < K' ∧ ¬ IsPerfectPower K' ∧ HasSpeed (K' ^ n) n → k ≤ K') : False := by
  have hvalid := candidate_valid hn hK hK_odd h5 h25 (by
    rw [v2_of_eq hq2K h2Keq hq2K0, v2_of_eq hq2n h2neq hq2n0]; exact hv2eq)
  have hle := hk_le K hvalid
  rw [← v5_of_eq hq5 h5eq hq50] at he hr hrlt hKlt
  exact contradiction_of_small_root hn hk_gt hk5 hk_sp hvalid hle he hr hrlt hKlt

end OMA.P_oeis_a381949

theorem OMA.solution : type_of% @OMA.S_oeis_a381949.main := by
  open OMA.S_oeis_a381949 OMA.P_oeis_a381949 in
  intro n hn k hleast
  by_contra hk5
  have hk_mem := hleast.1
  have hk_gt : 1 < k := hk_mem.1
  have hk_sp : HasSpeed (k ^ n) n := hk_mem.2.2
  have hk_le : ∀ K, 1 < K ∧ ¬ IsPerfectPower K ∧ HasSpeed (K ^ n) n → k ≤ K :=
    fun K hK => hleast.2 hK
  -- Case 1: n ≥ 44
  by_cases h44 : 44 ≤ n
  · obtain ⟨K, hK1, hK2, hK3, hKbound⟩ := exists_candidate_odd_mul_five (n := n) (by omega)
    have hle := hk_le K ⟨hK1, hK2, hK3⟩
    have hK20 : K ≤ 20 * 2 ^ n :=
      hKbound.trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    have h5v : 5 ^ padicValNat 5 n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h5v_le : padicValNat 5 n ≤ n :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _) h5v)
    have hbig := large_n_bound n h44
    have hmul : 5 ^ padicValNat 5 n * (K ^ 2 + 1) < 5 ^ n := by
      have hKsq : K ^ 2 + 1 ≤ 400 * 4 ^ n + 1 := by
        have : (20 * 2 ^ n) ^ 2 = 400 * 4 ^ n := by
          rw [mul_pow, show (2 ^ n) ^ 2 = 4 ^ n by rw [← pow_mul, mul_comm, pow_mul]; rfl]; norm_num
        nlinarith
      calc 5 ^ padicValNat 5 n * (K ^ 2 + 1)
          ≤ n * (400 * 4 ^ n + 1) := Nat.mul_le_mul h5v hKsq
        _ < 5 ^ n := hbig
    have hpow_eq : 5 ^ n = 5 ^ padicValNat 5 n * 5 ^ (n - padicValNat 5 n) := by
      rw [← pow_add, Nat.add_sub_of_le h5v_le]
    rw [hpow_eq] at hmul
    have hineq : K ^ 2 + 1 < 5 ^ (n - padicValNat 5 n) :=
      Nat.lt_of_mul_lt_mul_left hmul
    exact contradiction_of_small_sqrt (by omega) hk_gt hk5 hk_sp ⟨hK1, hK2, hK3⟩ hle hineq
  -- Case 2: 3 ≤ n ≤ 43
  · -- First check if generic bound `(20 * 2^(n - v2(n)))^2 + 1 < 5^(n - v5(n))` suffices!
    have hlt44 : n < 44 := by omega
    interval_cases n
    · exact by_small_root (n := 3) (K := 55) (r := 57) (v2n := 0) (q2n := 3) (v2K := 4) (q2K := 189) (v5 := 0) (q5 := 3) (by norm_num) (by norm_num) ⟨27, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨26, by norm_num⟩ (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 4) (K := 5) (v2n := 2) (q2n := 1) (v2K := 3) (q2K := 3) (v5 := 0) (q5 := 4) (by norm_num) (by norm_num) ⟨2, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_root (n := 5) (K := 95) (r := 182) (v2n := 0) (q2n := 5) (v2K := 6) (q2K := 141) (v5 := 1) (q5 := 1) (by norm_num) (by norm_num) ⟨47, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨53, by norm_num⟩ (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 6) (K := 95) (v2n := 1) (q2n := 3) (v2K := 6) (q2K := 141) (v5 := 0) (q5 := 6) (by norm_num) (by norm_num) ⟨47, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_root (n := 7) (K := 385) (r := 45807) (v2n := 0) (q2n := 7) (v2K := 8) (q2K := 579) (v5 := 0) (q5 := 7) (by norm_num) (by norm_num) ⟨192, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨26858, by norm_num⟩ (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 8) (K := 95) (v2n := 3) (q2n := 1) (v2K := 6) (q2K := 141) (v5 := 0) (q5 := 8) (by norm_num) (by norm_num) ⟨47, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_root (n := 9) (K := 1535) (r := 280182) (v2n := 0) (q2n := 9) (v2K := 10) (q2K := 2301) (v5 := 0) (q5 := 9) (by norm_num) (by norm_num) ⟨767, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨40193, by norm_num⟩ (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_root (n := 10) (K := 1535) (r := 280182) (v2n := 1) (q2n := 5) (v2K := 10) (q2K := 2301) (v5 := 1) (q5 := 2) (by norm_num) (by norm_num) ⟨767, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨40193, by norm_num⟩ (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 11) (K := 6145) (v2n := 0) (q2n := 11) (v2K := 12) (q2K := 9219) (v5 := 0) (q5 := 11) (by norm_num) (by norm_num) ⟨3072, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 12) (K := 9215) (v2n := 2) (q2n := 3) (v2K := 11) (q2K := 41463) (v5 := 0) (q5 := 12) (by norm_num) (by norm_num) ⟨4607, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_root (n := 13) (K := 57345) (r := 123327057) (v2n := 0) (q2n := 13) (v2K := 14) (q2K := 200711) (v5 := 0) (q5 := 13) (by norm_num) (by norm_num) ⟨28672, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨12459674, by norm_num⟩ (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 14) (K := 57345) (v2n := 1) (q2n := 7) (v2K := 14) (q2K := 200711) (v5 := 0) (q5 := 14) (by norm_num) (by norm_num) ⟨28672, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_root (n := 15) (K := 98305) (r := 5006139557) (v2n := 0) (q2n := 15) (v2K := 16) (q2K := 147459) (v5 := 1) (q5 := 3) (by norm_num) (by norm_num) ⟨49152, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨4106065226, by norm_num⟩ (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 16) (v2 := 4) (q2 := 1) (v5 := 0) (q5 := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 17) (K := 393215) (v2n := 0) (q2n := 17) (v2K := 18) (q2K := 589821) (v5 := 0) (q5 := 17) (by norm_num) (by norm_num) ⟨196607, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 18) (K := 393215) (v2n := 1) (q2n := 9) (v2K := 18) (q2K := 589821) (v5 := 0) (q5 := 18) (by norm_num) (by norm_num) ⟨196607, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 19) (K := 1572865) (v2n := 0) (q2n := 19) (v2K := 20) (q2K := 2359299) (v5 := 0) (q5 := 19) (by norm_num) (by norm_num) ⟨786432, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 20) (K := 262145) (v2n := 2) (q2n := 5) (v2K := 19) (q2K := 131073) (v5 := 1) (q5 := 4) (by norm_num) (by norm_num) ⟨131072, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 21) (K := 6291455) (v2n := 0) (q2n := 21) (v2K := 22) (q2K := 9437181) (v5 := 0) (q5 := 21) (by norm_num) (by norm_num) ⟨3145727, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 22) (v2 := 1) (q2 := 11) (v5 := 0) (q5 := 22) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 23) (K := 58720255) (v2n := 0) (q2n := 23) (v2K := 24) (q2K := 205520889) (v5 := 0) (q5 := 23) (by norm_num) (by norm_num) ⟨29360127, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 24) (v2 := 3) (q2 := 3) (v5 := 0) (q5 := 24) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_small_sqrt (n := 25) (K := 100663295) (v2n := 0) (q2n := 25) (v2K := 26) (q2K := 150994941) (v5 := 2) (q5 := 1) (by norm_num) (by norm_num) ⟨50331647, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 26) (v2 := 1) (q2 := 13) (v5 := 0) (q5 := 26) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 27) (v2 := 0) (q2 := 27) (v5 := 0) (q5 := 27) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 28) (v2 := 2) (q2 := 7) (v5 := 0) (q5 := 28) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 29) (v2 := 0) (q2 := 29) (v5 := 0) (q5 := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 30) (v2 := 1) (q2 := 15) (v5 := 1) (q5 := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 31) (v2 := 0) (q2 := 31) (v5 := 0) (q5 := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 32) (v2 := 5) (q2 := 1) (v5 := 0) (q5 := 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 33) (v2 := 0) (q2 := 33) (v5 := 0) (q5 := 33) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 34) (v2 := 1) (q2 := 17) (v5 := 0) (q5 := 34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 35) (v2 := 0) (q2 := 35) (v5 := 1) (q5 := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 36) (v2 := 2) (q2 := 9) (v5 := 0) (q5 := 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 37) (v2 := 0) (q2 := 37) (v5 := 0) (q5 := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 38) (v2 := 1) (q2 := 19) (v5 := 0) (q5 := 38) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 39) (v2 := 0) (q2 := 39) (v5 := 0) (q5 := 39) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 40) (v2 := 3) (q2 := 5) (v5 := 1) (q5 := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 41) (v2 := 0) (q2 := 41) (v5 := 0) (q5 := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 42) (v2 := 1) (q2 := 21) (v5 := 0) (q5 := 42) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
    · exact by_generic_bound (n := 43) (v2 := 0) (q2 := 43) (v5 := 0) (q5 := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_gt hk5 hk_sp hk_le
