import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2

open Polynomial in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2.H2 := by
  intro q e hq he hodd
  set n := 2 * e
  set Φ : ℤ := (cyclotomic n ℤ).eval (q : ℤ)
  have hΦpos : 0 < Φ := cyclotomic_pos' n (by exact_mod_cast (show 1 < q by omega))
  have hΦ0 : Φ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΦpos.ne'
  have h0 : eval 0 (cyclotomic n ℤ) = 1 := by
    rw [← coeff_zero_eq_eval_zero]; exact cyclotomic_coeff_zero ℤ (by omega)
  have hnot2 : ¬ (2 : ℤ) ∣ Φ := fun h2 => by
    have hnp : ∀ {p}, p.Prime → ∀ k, p ^ k ≠ n := fun hp k hk => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow ⟨e, hk⟩)
      subst this; rcases hodd with ⟨c, rfl⟩
      rcases k with _ | _ | k <;> simp [n, pow_add] at hk <;> omega
    have h20 : (Φ : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
    have hev (a : ℤ) (ha : eval a (cyclotomic n ℤ) = 1) (hq2 : (q : ZMod 2) = a) : False := by
      have h1 := cyclotomic.eval_apply (q : ℤ) n (Int.castRingHom (ZMod 2))
      have h2 := cyclotomic.eval_apply a n (Int.castRingHom (ZMod 2))
      simp_all [Φ]
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact hev 0 h0 (by rw [← two_mul]; push_cast; simp [show (2 : ZMod 2) = 0 by decide])
    · exact hev 1 (eval_one_cyclotomic_not_prime_pow hnp) (by push_cast; simp [show (2 : ZMod 2) = 0 by decide])
  obtain ⟨r, hr, hrΦ, hrn⟩ : ∃ r, r.Prime ∧ r ∣ Φ.natAbs ∧ ¬ r ∣ n := by
    by_contra hcon; push Not at hcon
    have hdvd : Φ.natAbs ∣ e := by
      rw [← Nat.factorization_le_iff_dvd hΦ0 (by omega)]
      intro p
      by_cases hp : p.Prime
      · by_cases hpd : p ∣ Φ.natAbs
        · have := Fact.mk hp
          have hpn := hcon p hp hpd
          have hp2 : p ≠ 2 := by rintro rfl; exact hnot2 (Int.natCast_dvd.mpr hpd)
          have hpe : p ∣ e := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left hpn
          have hpΦ : (p : ℤ) ∣ Φ := Int.natCast_dvd.mpr hpd
          have hle1 : Φ.natAbs.factorization p ≤ 1 := by
            obtain ⟨m, hm⟩ := hpn
            have hp2le := hp.two_le
            have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hm; omega
            have hmn : m ∈ n.properDivisors :=
              Nat.mem_properDivisors.mpr ⟨⟨p, by linarith⟩, by nlinarith⟩
            have hdvdZ : ((q : ℤ) ^ m - 1) * Φ ∣ (q : ℤ) ^ n - 1 := by
              simpa [Φ] using map_dvd (evalRingHom (q : ℤ))
                (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmn)
            have hpq : ¬ p ∣ q := fun h => by
              have hq0 : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
              have hΦp : (Φ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpΦ
              have h1 := cyclotomic.eval_apply (q : ℤ) n (Int.castRingHom (ZMod p))
              have h2 := cyclotomic.eval_apply 0 n (Int.castRingHom (ZMod p))
              simp_all [Φ]
            have hqn : (q : ZMod p) ^ n = 1 := sub_eq_zero.mp <| by
              simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
                (hpΦ.trans ((dvd_mul_left _ _).trans hdvdZ))
            have hord : orderOf (q : ZMod p) ∣ m :=
              ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm.coprime_dvd_left
                (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (by rwa [Ne, ZMod.natCast_eq_zero_iff])))).dvd_of_dvd_mul_left
                (hm ▸ orderOf_dvd_of_pow_eq_one hqn)
            have hqm : p ∣ q ^ m - 1 := by
              rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
                Nat.cast_pow, Nat.cast_one, orderOf_dvd_iff_pow_eq_one.mp hord, sub_self]
            have hqm1 : 1 < q ^ m := Nat.one_lt_pow hm0.ne' (by omega)
            have hqn1 : 1 < q ^ n := Nat.one_lt_pow (by omega) (by omega)
            have hlte := padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) hqm1 hqm
              (fun h => hpq (hp.dvd_of_dvd_pow h)) hp.ne_zero
            have hdvdN : (q ^ m - 1) * Φ.natAbs ∣ q ^ n - 1 := by
              rw [← Int.natCast_dvd_natCast]; push_cast [hqm1.le, hqn1.le]
              rwa [abs_of_pos hΦpos]
            have hfac := (Nat.factorization_le_iff_dvd (mul_ne_zero (by omega) hΦ0) (by omega)).mpr hdvdN p
            have hqpow : (q ^ m) ^ p - 1 ^ p = q ^ n - 1 := by rw [one_pow, ← pow_mul, hm, mul_comm]
            rw [Nat.factorization_mul (by omega) hΦ0, Finsupp.add_apply, ← hqpow] at hfac
            simp only [Nat.factorization_def _ hp] at hfac ⊢
            rw [hlte, padicValNat_self] at hfac; omega
          exact hle1.trans ((hp.dvd_iff_one_le_factorization (by omega)).mp hpe)
        · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hsub : (Finset.range (Nat.log 2 e + 1)).image (2 ^ ·) ⊆ (Finset.range e).filter e.Coprime := by
      intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hcop := (Nat.coprime_two_right.mpr hodd).pow_right j
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_ne ((Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
        (Nat.pow_log_le_self 2 (by omega))) fun h => by rw [h] at hcop; simp at hcop; omega, hcop⟩
    have hbig : e < 2 ^ e.totient :=
      (Nat.lt_pow_succ_log_self (by norm_num) e).trans_le <| Nat.pow_le_pow_right (by norm_num) <| by
        rw [Nat.totient_eq_card_coprime]
        simpa [Finset.card_image_of_injective _ (Nat.pow_right_injective le_rfl)] using Finset.card_le_card hsub
    have hφ : n.totient = e.totient := by
      rw [Nat.totient_mul (Nat.coprime_two_left.mpr hodd), Nat.totient_two, one_mul]
    have hsize : ((q : ℤ) - 1) ^ n.totient < Φ := by
      have h := sub_one_pow_totient_lt_cyclotomic_eval (show 2 ≤ n by omega)
        (show (1 : ℝ) < q by exact_mod_cast (show 1 < q by omega))
      have hev := cyclotomic.eval_apply (q : ℤ) n (Int.castRingHom ℝ)
      simp only [eq_intCast, Int.cast_natCast] at hev; rw [hev] at h; exact_mod_cast h
    have h2le : (2 : ℤ) ^ n.totient ≤ ((q : ℤ) - 1) ^ n.totient :=
      pow_le_pow_left₀ (by norm_num) (by omega) _
    have hle := Nat.le_of_dvd (by omega) hdvd
    have habs : (Φ.natAbs : ℤ) = Φ := Int.natAbs_of_nonneg hΦpos.le
    have : (e : ℤ) < Φ := ((by exact_mod_cast hbig : (e : ℤ) < 2 ^ e.totient).trans_le (hφ ▸ h2le)).trans (hφ ▸ hsize)
    omega
  have := Fact.mk hr
  have hroot : IsRoot (cyclotomic n (ZMod r)) (q : ZMod r) := by
    have h := cyclotomic.eval_apply (q : ℤ) n (Int.castRingHom (ZMod r))
    simp only [eq_intCast, Int.cast_natCast] at h
    exact (IsRoot.def.mpr <| h.symm ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hrΦ))
  have : NeZero (n : ZMod r) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have hprim : IsPrimitiveRoot (q : ZMod r) n := isRoot_cyclotomic_iff.mp hroot
  have hord : orderOf (q : ZMod r) = n := hprim.eq_orderOf.symm
  have hrlt : n < r := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) (hord ▸ ZMod.orderOf_dvd_card_sub_one (hprim.ne_zero (by omega)))
    omega
  have hpow : (q : ZMod r) ^ e = -1 :=
    (mul_self_eq_one_iff.mp (by rw [← pow_add, ← two_mul]; exact hprim.pow_eq_one)).resolve_left fun h => by
      have := orderOf_le_of_pow_eq_one (by omega) h; omega
  have hre : r ∣ q ^ e + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hpow, neg_add_cancel]
  have hrq : ¬ r ∣ q + 1 := fun h => by
    have h1 : (q : ZMod r) = -1 := eq_neg_of_add_eq_zero_left (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h)
    have := orderOf_le_of_pow_eq_one (by norm_num) (show (q : ZMod r) ^ 2 = 1 by rw [h1]; norm_num)
    omega
  obtain ⟨N, hN⟩ : q + 1 ∣ q ^ e + 1 := by simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow q 1
  exact ⟨r, hr, hrlt, by rw [hN, Nat.mul_div_cancel_left _ (by omega)]; exact (hr.dvd_mul.mp (hN ▸ hre)).resolve_left hrq⟩
