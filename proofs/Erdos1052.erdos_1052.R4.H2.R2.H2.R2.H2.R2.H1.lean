import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R4.H2.R2.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H2.R2.H2.R2.H2.R2
-- Credit: @josusanmartin
-- Writing x = q ^ (e / p), Fermat gives x = q ^ e mod p; the cofactor (x ^ p + 1) / (x + 1) has p-adic valuation exactly 1 by lifting the exponent and exceeds p, so it has a prime factor r other than p, which cannot divide x + 1, hence x has order 2 p mod r and 2 p divides r - 1.

lemma oma_geom (x p r Ψ : ℕ) (hp : Odd p) (hΨ : x ^ p + 1 = (x + 1) * Ψ) (hr : r ∣ x + 1) :
    (Ψ : ZMod r) = p := by
  have hG := geom_sum₂_mul (x : ℤ) (-1) p
  rw [Odd.neg_one_pow hp, sub_neg_eq_add, sub_neg_eq_add] at hG
  have hZ : ((x : ℤ) ^ p + 1) = ((x : ℤ) + 1) * Ψ := by exact_mod_cast hΨ
  have hΨG : (Ψ : ℤ) = ∑ i ∈ Finset.range p, (x : ℤ) ^ i * (-1) ^ (p - 1 - i) := by
    have hne : (x : ℤ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [← hZ, ← hG, mul_comm]
  have ha : (x : ZMod r) = -1 := by
    have h0 : ((x + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h1 := congrArg (Int.cast : ℤ → ZMod r) hΨG
  push_cast at h1
  rw [h1, ha]
  have heven : Even (p - 1) := Nat.Odd.sub_odd hp odd_one
  rw [Finset.sum_congr rfl (g := fun _ => ((-1 : ZMod r)) ^ (p - 1)) (fun i hi => by
    have hi' := Finset.mem_range.mp hi
    rw [← pow_add]
    congr 1
    omega)]
  rw [Finset.sum_const, Finset.card_range, Even.neg_one_pow heven, nsmul_eq_mul, mul_one]

lemma oma_big (x p : ℕ) (hx : 2 ≤ x) (hp : 5 ≤ p) : (x + 1) * p < x ^ p + 1 := by
  induction p, hp using Nat.le_induction with
  | base =>
    have h4 : 2 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx 4
    have h5 : x ^ 5 = x ^ 4 * x := pow_succ x 4
    nlinarith
  | succ n hn ih =>
    have h2 : x ^ 2 ≤ x ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : x ^ (n + 1) = x ^ n * x := pow_succ x n
    nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2.H1 := by
  intro p q e hp hp3 hq he hpe hpqe
  haveI := Fact.mk hp
  obtain ⟨f, rfl⟩ := hpe
  have hf : (p * f) / p = f := Nat.mul_div_cancel_left f hp.pos
  rw [hf]
  obtain ⟨x, hx⟩ : ∃ x, x = q ^ f := ⟨_, rfl⟩
  have hqe : q ^ (p * f) = x ^ p := by rw [hx, ← pow_mul, mul_comm]
  rw [hqe] at hpqe ⊢
  rw [← hx]
  have hf0 : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
  have hx2 : 2 ≤ x := by
    rw [hx]
    exact hq.trans_le (le_self_pow (by omega) hf0.ne')
  have h1 : p ∣ x + 1 := by
    have h := (ZMod.natCast_eq_zero_iff (x ^ p + 1) p).mpr hpqe
    push_cast at h
    rw [ZMod.pow_card] at h
    exact (ZMod.natCast_eq_zero_iff (x + 1) p).mp (by push_cast; exact h)
  refine ⟨h1, ?_⟩
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨Ψ, hΨ⟩ : x + 1 ∣ x ^ p + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow x 1 hpodd
  have hpx : ¬ p ∣ x := by
    intro h
    have h' := (Nat.dvd_add_right h).mp h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h')
  have hΨ0 : Ψ ≠ 0 := by
    rintro rfl
    simp at hΨ
  have hlte := padicValNat.pow_add_pow (p := p) (x := x) (y := 1) hpodd (by simpa using h1) hpx hpodd
  rw [one_pow, padicValNat_self, hΨ, padicValNat.mul (by omega) hΨ0] at hlte
  have hvΨ : padicValNat p Ψ = 1 := by omega
  have hpΨ : p ∣ Ψ := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨m, hm⟩ := hpΨ
  have hpm : ¬ p ∣ m := by
    rintro ⟨k, hk⟩
    have h2 : p ^ 2 ∣ Ψ := ⟨k, by rw [hm, hk]; ring⟩
    have h3 := (padicValNat_dvd_iff_le hΨ0).mp h2
    omega
  have hp5 : 5 ≤ p := by
    rcases Nat.lt_or_ge p 5 with h | h
    · interval_cases p
      norm_num at hp
    · exact h
  have hbig := oma_big x p hx2 hp5
  have hm1 : 1 < m := by
    by_contra hcon
    have hle : m ≤ 1 := by omega
    have h4 : (x + 1) * (p * m) ≤ (x + 1) * (p * 1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
    rw [mul_one, ← hm, ← hΨ] at h4
    omega
  obtain ⟨r, hr_def⟩ : ∃ r, r = m.minFac := ⟨_, rfl⟩
  have hr : r.Prime := hr_def ▸ Nat.minFac_prime (by omega)
  have hrm : r ∣ m := hr_def ▸ Nat.minFac_dvd m
  have hrp : r ≠ p := fun h => hpm (h ▸ hrm)
  have hrΨ : r ∣ Ψ := hm ▸ dvd_mul_of_dvd_right hrm p
  have hrY : r ∣ x ^ p + 1 := hΨ ▸ dvd_mul_of_dvd_right hrΨ _
  have hry : ¬ r ∣ x + 1 := by
    intro h
    have hz := oma_geom x p r Ψ hpodd hΨ h
    have h0 : ((Ψ : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrΨ
    rw [hz] at h0
    have h5 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h5)
  refine ⟨r, hr, ?_, hrY⟩
  haveI := Fact.mk hr
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hx2' : 2 ∣ x := by omega
    have h6 : 2 ∣ x ^ p := dvd_pow hx2' (by omega)
    omega
  have ha : (x : ZMod r) ^ p = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrY
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have ha0 : (x : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at ha
    exact one_ne_zero (neg_eq_zero.mp ha.symm)
  have hdvd : orderOf (x : ZMod r) ∣ 2 * p :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_mul', ha]; norm_num)
  have hn1 : ¬ orderOf (x : ZMod r) ∣ p := by
    intro h
    have h7 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [ha] at h7
    haveI : Fact (2 < r) := ⟨by have := hr.two_le; omega⟩
    exact ZMod.neg_one_ne_one h7
  have hn2 : ¬ orderOf (x : ZMod r) ∣ 2 := by
    intro h
    have h2 := orderOf_dvd_iff_pow_eq_one.mp h
    obtain ⟨k, hk⟩ := hpodd
    have h8 : (x : ZMod r) ^ p = (x : ZMod r) := by
      rw [hk, pow_succ, pow_mul, h2, one_pow, one_mul]
    rw [ha] at h8
    apply hry
    have h9 : ((x + 1 : ℕ) : ZMod r) = 0 := by
      push_cast
      rw [← h8]
      ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp h9
  have hord : orderOf (x : ZMod r) = 2 * p := by
    by_cases hpd : p ∣ orderOf (x : ZMod r)
    · obtain ⟨k, hk⟩ := hpd
      rw [hk] at hdvd hn1 ⊢
      have hk2 : k ∣ 2 := by
        rw [mul_comm 2 p] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
      have hk2' : k ≤ 2 := Nat.le_of_dvd (by norm_num) hk2
      interval_cases k
      · simp at hk2
      · simp at hn1
      · ring
    · have hcop : Nat.Coprime (orderOf (x : ZMod r)) p :=
        (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd))
      exact absurd (hcop.dvd_of_dvd_mul_right hdvd) hn2
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one ha0
