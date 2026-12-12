import OMAStatements.S_mo_237436

open OMA.S_mo_237436

theorem OMA.solution : type_of% @OMA.S_mo_237436.main := by
  intro R K G M V _ _ _ _ _ _ _ k I rho tau alpha phi chi i q j p red
  intro hi_inj hiq_ex hq_surj hrho_i hrho_q hphi_I hchi_I
  intro hj_inj hjp_ex hp_surj htau_j htau_p hred_surj hred_eq
  set v0 : V := red (i 1) with hv0_def
  have hred_i : ∀ x : R, red (i x) = k x • v0 := by
    intro x
    have hx : i x = x • i 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hx, map_smulₛₗ, hv0_def]
  have hpv0 : p v0 = 0 := by
    by_contra hpv0_ne
    rcases hchi_I with ⟨g, hgI, hchig⟩
    rcases hred_surj (j 1) with ⟨m, hm⟩
    have hq_sub : q (rho g m - m) = 0 := by
      rw [map_sub, hrho_q, hphi_I g hgI, one_mul, sub_self]
    rcases (hiq_ex (rho g m - m)).mp hq_sub with ⟨x, hx⟩
    have h1 : j (chi g - 1) = k x • v0 := by
      calc j (chi g - 1)
          = j (chi g * 1) - j 1 := by rw [mul_one, map_sub]
        _ = tau g (j 1) - j 1 := by rw [htau_j]
        _ = tau g (red m) - red m := by rw [hm]
        _ = red (rho g m) - red m := by rw [← hred_eq]
        _ = red (rho g m - m) := by rw [map_sub]
        _ = red (i x) := by rw [hx]
        _ = k x • v0 := hred_i x
    have h2 : k x * p v0 = 0 := by
      have h0 : p (j (chi g - 1)) = 0 := hjp_ex.apply_apply_eq_zero (chi g - 1)
      rw [h1, map_smul, smul_eq_mul] at h0
      exact h0
    have hkx : k x = 0 := (mul_eq_zero.mp h2).resolve_right hpv0_ne
    have hj0 : j (chi g - 1) = j 0 := by
      rw [h1, hkx, zero_smul, map_zero]
    have hsub0 : chi g - 1 = 0 := hj_inj hj0
    exact hchig (sub_eq_zero.mp hsub0)
  rcases (hjp_ex v0).mp hpv0 with ⟨a, ha⟩
  have hred_i_j : ∀ x : R, red (i x) = j (a * k x) := by
    intro x
    rw [hred_i x, ← ha, ← map_smul, smul_eq_mul, mul_comm]
  rcases hq_surj 1 with ⟨m1, hm1⟩
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hred_i0 : ∀ x : R, red (i x) = 0 := by
      intro x
      rw [hred_i_j x, ha0, zero_mul, map_zero]
    have hred_fac : ∀ m : M, red m = k (q m) • red m1 := by
      intro m
      have hq0 : q (m - q m • m1) = 0 := by
        rw [map_sub, map_smul, hm1, smul_eq_mul, mul_one, sub_self]
      rcases (hiq_ex (m - q m • m1)).mp hq0 with ⟨x, hx⟩
      have h0 : red (m - q m • m1) = 0 := by
        rw [← hx, hred_i0 x]
      rw [map_sub, map_smulₛₗ] at h0
      exact sub_eq_zero.mp h0
    rcases hp_surj 1 with ⟨v1, hv1⟩
    rcases hred_surj v1 with ⟨m2, hm2⟩
    have hpm1_ne : p (red m1) ≠ 0 := by
      intro h0
      have h1 : (1 : K) = 0 := by
        calc (1 : K) = p v1 := hv1.symm
          _ = p (red m2) := by rw [hm2]
          _ = p (k (q m2) • red m1) := by rw [hred_fac m2]
          _ = k (q m2) * p (red m1) := by rw [map_smul, smul_eq_mul]
          _ = 0 := by rw [h0, mul_zero]
      exact one_ne_zero h1
    rcases hred_surj (j 1) with ⟨m3, hm3⟩
    have hkm3 : k (q m3) = 0 := by
      have h0 : p (j 1) = 0 := hjp_ex.apply_apply_eq_zero 1
      rw [← hm3, hred_fac m3, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_right hpm1_ne
    have hj10 : j (1 : K) = j 0 := by
      rw [← hm3, hred_fac m3, hkm3, zero_smul, map_zero]
    exact one_ne_zero (hj_inj hj10)
  have halpha : ∀ g : G, k (alpha g) = chi g := by
    intro g
    have h1 : j (chi g * a) = j (a * k (alpha g)) := by
      calc j (chi g * a)
          = tau g (j a) := (htau_j g a).symm
        _ = tau g v0 := by rw [ha]
        _ = red (rho g (i 1)) := (hred_eq g (i 1)).symm
        _ = red (i (alpha g * 1)) := by rw [hrho_i]
        _ = red (i (alpha g)) := by rw [mul_one]
        _ = j (a * k (alpha g)) := hred_i_j (alpha g)
    have h2 : chi g * a = a * k (alpha g) := hj_inj h1
    rw [mul_comm a (k (alpha g))] at h2
    exact (mul_right_cancel₀ ha_ne h2).symm
  set b : K := p (red m1) with hb_def
  have hp_red : ∀ m : M, p (red m) = b * k (q m) := by
    intro m
    have hq0 : q (m - q m • m1) = 0 := by
      rw [map_sub, map_smul, hm1, smul_eq_mul, mul_one, sub_self]
    rcases (hiq_ex (m - q m • m1)).mp hq0 with ⟨x, hx⟩
    have h0 : p (red (m - q m • m1)) = 0 := by
      rw [← hx, hred_i_j x, hjp_ex.apply_apply_eq_zero]
    rw [map_sub, map_smulₛₗ, map_sub, map_smul, smul_eq_mul] at h0
    have h1 : p (red m) = k (q m) * b := sub_eq_zero.mp h0
    rw [h1, mul_comm]
  have hb_ne : b ≠ 0 := by
    intro hb0
    rcases hp_surj 1 with ⟨v1, hv1⟩
    rcases hred_surj v1 with ⟨m2, hm2⟩
    have h1 : (1 : K) = 0 := by
      calc (1 : K) = p v1 := hv1.symm
        _ = p (red m2) := by rw [hm2]
        _ = b * k (q m2) := hp_red m2
        _ = 0 := by rw [hb0, zero_mul]
    exact one_ne_zero h1
  have hphi : ∀ g : G, k (phi g) = 1 := by
    intro g
    have h1 : b * k (phi g) = b * 1 := by
      calc b * k (phi g)
          = b * k (phi g * q m1) := by rw [hm1, mul_one]
        _ = b * k (q (rho g m1)) := by rw [hrho_q]
        _ = p (red (rho g m1)) := (hp_red (rho g m1)).symm
        _ = p (tau g (red m1)) := by rw [hred_eq]
        _ = p (red m1) := htau_p g (red m1)
        _ = b * 1 := by rw [hb_def, mul_one]
    exact mul_left_cancel₀ hb_ne h1
  exact ⟨halpha, hphi, a, b, ha_ne, hb_ne, hred_i_j, hp_red⟩
