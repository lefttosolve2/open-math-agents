import OMAReductions.R_oeis_a084745_R1
import Mathlib

namespace OeisA084745R1H1

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e == 0 then 1
    else
      let h := powMod fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 == 0 then sq else (sq * a) % m

private lemma powMod_spec : ∀ fuel a e m, e < 2 ^ fuel → 1 < m → powMod fuel a e m = a ^ e % m
  | 0, a, e, m, he, hm => by
    have : e = 0 := by omega
    subst this; simp [powMod, Nat.mod_eq_of_lt hm]
  | fuel + 1, a, e, m, he, hm => by
    unfold powMod
    split_ifs with he0 hev
    · simp only [beq_iff_eq] at he0; subst he0; simp [Nat.mod_eq_of_lt hm]
    · simp only [beq_iff_eq] at hev
      have h2p : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hsub := powMod_spec fuel a (e / 2) m (by omega) hm
      rw [hsub]; dsimp only
      rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · simp only [beq_iff_eq] at hev
      have h2p : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hsub := powMod_spec fuel a (e / 2) m (by omega) hm
      rw [hsub]; dsimp only
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (e / 2 + e / 2) % m := by
        rw [← Nat.mul_mod, ← pow_add]
      rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private lemma dvd_sub_one_of_mod_eq_one (m d : ℕ) (h : m % d = 1) : d ∣ m - 1 := by
  have hd := Nat.div_add_mod m d
  rw [h] at hd
  exact ⟨m / d, by omega⟩

private lemma mod_eq_one_of_dvd_sub_one (m d : ℕ) (hd : 1 < d) (hm : 1 ≤ m) (h : d ∣ m - 1) : m % d = 1 := by
  obtain ⟨k, hk⟩ := h
  have : m = d * k + 1 := by omega
  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

private lemma pocklington_one (p q a : ℕ) (hp1 : 1 < p) (hq : q.Prime) (hdvd : q ∣ p - 1)
    (hsq : p < q * q)
    (hfermat : powMod 64 a (p - 1) p = 1)
    (hcop : Nat.gcd (powMod 64 a ((p - 1) / q) p - 1) p = 1)
    (hlt : p - 1 < 2 ^ 64) : p.Prime := by
  by_contra hnp
  set r := p.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ p := Nat.minFac_dvd p
  have hrsq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  haveI : Fact r.Prime := ⟨hrp⟩
  have ha1 : a ^ (p - 1) % p = 1 := by rw [← powMod_spec 64 a (p - 1) p hlt hp1]; exact hfermat
  have ha1_pos : 1 ≤ a ^ (p - 1) := by
    cases h0 : a ^ (p - 1) with
    | zero => rw [h0] at ha1; simp at ha1
    | succ _ => omega
  have ha1r : ((a : ZMod r)) ^ (p - 1) = 1 := by
    have h1 : p ∣ a ^ (p - 1) - 1 := dvd_sub_one_of_mod_eq_one _ _ ha1
    have hr1 : r ∣ a ^ (p - 1) - 1 := dvd_trans hrd h1
    have hmod : a ^ (p - 1) % r = 1 := mod_eq_one_of_dvd_sub_one _ _ hrp.one_lt ha1_pos hr1
    have := congrArg (fun x : ℕ => (x : ZMod r)) (Nat.div_add_mod (a ^ (p - 1)) r)
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, hmod, Nat.cast_one] at this
    simpa [Nat.cast_pow] using this.symm
  have hne : ((a : ZMod r)) ^ ((p - 1) / q) ≠ 1 := by
    intro heq
    have hmod_r : a ^ ((p - 1) / q) % r = 1 := by
      have hcast : (((a ^ ((p - 1) / q)) : ℕ) : ZMod r) = (1 : ℕ) := by simpa [Nat.cast_pow] using heq
      by_cases hz : a ^ ((p - 1) / q) = 0
      · rw [hz] at hcast; simp at hcast
      · have hsub : ((a ^ ((p - 1) / q) - 1 : ℕ) : ZMod r) = 0 := by
          rw [Nat.cast_sub (by omega), hcast]; simp
        have hd := (ZMod.natCast_eq_zero_iff _ _).mp hsub
        exact mod_eq_one_of_dvd_sub_one _ _ hrp.one_lt (by omega) hd
    have hpow_mod : powMod 64 a ((p - 1) / q) p = a ^ ((p - 1) / q) % p :=
      powMod_spec 64 a ((p - 1) / q) p (lt_of_le_of_lt (Nat.div_le_self _ _) hlt) hp1
    have hr_dvd_pow : r ∣ powMod 64 a ((p - 1) / q) p - 1 := by
      rw [hpow_mod]
      have hcong : a ^ ((p - 1) / q) % p % r = 1 := by
        rw [Nat.mod_mod_of_dvd (a ^ ((p - 1) / q)) hrd]; exact hmod_r
      exact dvd_sub_one_of_mod_eq_one _ _ hcong
    have hdg : r ∣ Nat.gcd (powMod 64 a ((p - 1) / q) p - 1) p := Nat.dvd_gcd hr_dvd_pow hrd
    rw [hcop] at hdg
    exact hrp.ne_one (Nat.eq_one_of_dvd_one hdg)
  have hord_dvd : orderOf ((a : ZMod r)) ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha1r
  have hord_ndvd : ¬ orderOf ((a : ZMod r)) ∣ (p - 1) / q := fun hd => hne (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hq_dvd_ord : q ∣ orderOf ((a : ZMod r)) := by
    by_contra hnd
    have hcop_q : Nat.Coprime q (orderOf ((a : ZMod r))) := hq.coprime_iff_not_dvd.mpr hnd
    obtain ⟨t, ht⟩ := hdvd
    have hmul : orderOf ((a : ZMod r)) ∣ q * t := by rwa [← ht]
    have ht_dvd : orderOf ((a : ZMod r)) ∣ t := hcop_q.symm.dvd_of_dvd_mul_left hmul
    have hteq : (p - 1) / q = t := by rw [ht, Nat.mul_div_cancel_left t hq.pos]
    exact hord_ndvd (hteq ▸ ht_dvd)
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at ha1r; exact zero_ne_one ha1r
  have hflt : ((a : ZMod r)) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne0
  have hord_r : orderOf ((a : ZMod r)) ∣ r - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hqr : q ∣ r - 1 := dvd_trans hq_dvd_ord hord_r
  have hqle : q ≤ r - 1 := Nat.le_of_dvd (by have := hrp.two_le; omega) hqr
  have hlt_r : q < r := by have := hrp.two_le; omega
  have hsq2 : q * q < r * r := Nat.mul_lt_mul'' hlt_r hlt_r
  have hr2 : r * r ≤ p := by simpa [sq] using hrsq
  omega

private lemma pocklington_two (p q1 q2 a : ℕ) (hp1 : 1 < p) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (hne12 : q1 ≠ q2) (hdvd1 : q1 ∣ p - 1) (hdvd2 : q2 ∣ p - 1)
    (hsq : p < (q1 * q2) * (q1 * q2))
    (hfermat : powMod 64 a (p - 1) p = 1)
    (hcop1 : Nat.gcd (powMod 64 a ((p - 1) / q1) p - 1) p = 1)
    (hcop2 : Nat.gcd (powMod 64 a ((p - 1) / q2) p - 1) p = 1)
    (hlt : p - 1 < 2 ^ 64) : p.Prime := by
  by_contra hnp
  set r := p.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ p := Nat.minFac_dvd p
  have hrsq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  haveI : Fact r.Prime := ⟨hrp⟩
  have ha1 : a ^ (p - 1) % p = 1 := by rw [← powMod_spec 64 a (p - 1) p hlt hp1]; exact hfermat
  have ha1_pos : 1 ≤ a ^ (p - 1) := by
    cases h0 : a ^ (p - 1) with
    | zero => rw [h0] at ha1; simp at ha1
    | succ _ => omega
  have ha1r : ((a : ZMod r)) ^ (p - 1) = 1 := by
    have h1 : p ∣ a ^ (p - 1) - 1 := dvd_sub_one_of_mod_eq_one _ _ ha1
    have hr1 : r ∣ a ^ (p - 1) - 1 := dvd_trans hrd h1
    have hmod : a ^ (p - 1) % r = 1 := mod_eq_one_of_dvd_sub_one _ _ hrp.one_lt ha1_pos hr1
    have := congrArg (fun x : ℕ => (x : ZMod r)) (Nat.div_add_mod (a ^ (p - 1)) r)
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, hmod, Nat.cast_one] at this
    simpa [Nat.cast_pow] using this.symm
  have hord_dvd : orderOf ((a : ZMod r)) ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha1r
  have hq_dvd : ∀ q : ℕ, q.Prime → q ∣ p - 1 →
      Nat.gcd (powMod 64 a ((p - 1) / q) p - 1) p = 1 → q ∣ orderOf ((a : ZMod r)) := by
    intro q hq hdvd hcop
    have hne : ((a : ZMod r)) ^ ((p - 1) / q) ≠ 1 := by
      intro heq
      have hmod_r : a ^ ((p - 1) / q) % r = 1 := by
        have hcast : (((a ^ ((p - 1) / q)) : ℕ) : ZMod r) = (1 : ℕ) := by simpa [Nat.cast_pow] using heq
        by_cases hz : a ^ ((p - 1) / q) = 0
        · rw [hz] at hcast; simp at hcast
        · have hsub : ((a ^ ((p - 1) / q) - 1 : ℕ) : ZMod r) = 0 := by
            rw [Nat.cast_sub (by omega), hcast]; simp
          have hd := (ZMod.natCast_eq_zero_iff _ _).mp hsub
          exact mod_eq_one_of_dvd_sub_one _ _ hrp.one_lt (by omega) hd
      have hpow_mod : powMod 64 a ((p - 1) / q) p = a ^ ((p - 1) / q) % p :=
        powMod_spec 64 a ((p - 1) / q) p (lt_of_le_of_lt (Nat.div_le_self _ _) hlt) hp1
      have hr_dvd_pow : r ∣ powMod 64 a ((p - 1) / q) p - 1 := by
        rw [hpow_mod]
        have hcong : a ^ ((p - 1) / q) % p % r = 1 := by
          rw [Nat.mod_mod_of_dvd (a ^ ((p - 1) / q)) hrd]; exact hmod_r
        exact dvd_sub_one_of_mod_eq_one _ _ hcong
      have hdg : r ∣ Nat.gcd (powMod 64 a ((p - 1) / q) p - 1) p := Nat.dvd_gcd hr_dvd_pow hrd
      rw [hcop] at hdg
      exact hrp.ne_one (Nat.eq_one_of_dvd_one hdg)
    have hord_ndvd : ¬ orderOf ((a : ZMod r)) ∣ (p - 1) / q := fun hd => hne (orderOf_dvd_iff_pow_eq_one.mp hd)
    by_contra hnd
    have hcop_q : Nat.Coprime q (orderOf ((a : ZMod r))) := hq.coprime_iff_not_dvd.mpr hnd
    obtain ⟨t, ht⟩ := hdvd
    have hmul : orderOf ((a : ZMod r)) ∣ q * t := by rwa [← ht]
    have ht_dvd : orderOf ((a : ZMod r)) ∣ t := hcop_q.symm.dvd_of_dvd_mul_left hmul
    have hteq : (p - 1) / q = t := by rw [ht, Nat.mul_div_cancel_left t hq.pos]
    exact hord_ndvd (hteq ▸ ht_dvd)
  have h1 := hq_dvd q1 hq1 hdvd1 hcop1
  have h2 := hq_dvd q2 hq2 hdvd2 hcop2
  have hcop12 : Nat.Coprime q1 q2 := (Nat.coprime_primes hq1 hq2).mpr hne12
  have h12 : q1 * q2 ∣ orderOf ((a : ZMod r)) := hcop12.mul_dvd_of_dvd_of_dvd h1 h2
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at ha1r; exact zero_ne_one ha1r
  have hord_r : orderOf ((a : ZMod r)) ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hqr : q1 * q2 ∣ r - 1 := dvd_trans h12 hord_r
  have hqle : q1 * q2 ≤ r - 1 := Nat.le_of_dvd (by have := hrp.two_le; omega) hqr
  have hlt_r : q1 * q2 < r := by have := hrp.two_le; omega
  have hsq2 : (q1 * q2) * (q1 * q2) < r * r := Nat.mul_lt_mul'' hlt_r hlt_r
  have hr2 : r * r ≤ p := by simpa [sq] using hrsq
  omega

private lemma prime_q2 : (131671037 : ℕ).Prime :=
  pocklington_one 131671037 671791 2 (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)

private lemma prime_11 : (11 ^ 18 - 18 : ℕ).Prime := by
  have heq : (11 ^ 18 - 18 : ℕ) = 5559917313492231463 := by norm_num
  rw [heq]
  exact pocklington_two 5559917313492231463 1289653 131671037 2
    (by norm_num) (by norm_num) prime_q2 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

end OeisA084745R1H1

theorem OMA.solution : OMA.R_oeis_a084745_R1.H1 := by
  intro n hle h2
  interval_cases n
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨3, by omega, by norm_num⟩
  · exact ⟨18, by omega, OeisA084745R1H1.prime_11⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨3, by omega, by norm_num⟩
  · exact ⟨6, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
