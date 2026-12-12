import OMAStatements.S_mo_237436
/-- Elementary linear algebra: red(i 1) lies on the line j(K) (otherwise the I-action would be
unipotent on V, contradicting chi ≠ 1 on I), is nonzero by surjectivity, and the rest follows. -/
theorem OMA.solution : type_of% @OMA.S_mo_237436.main := by
  intro R K G M V _ _ _ _ _ _ _ k I rho tau alpha phi chi i q j p red hi_inj hiq hq_surj
    hrho_i hq hphiI hchi hj_inj hjp hp_surj htau_j hp hred_surj hred
  obtain ⟨m0, hm0⟩ := hq_surj 1
  set v0 := red (i 1) with hv0
  set w0 := red m0 with hw0
  have hi1 : ∀ x, i x = x • i 1 := fun x => by rw [← map_smul, smul_eq_mul, mul_one]
  have hredi : ∀ x, red (i x) = k x • v0 := fun x => by rw [hi1, map_smulₛₗ]
  have decomp : ∀ m, ∃ x, m = q m • m0 + i x := fun m => by
    have h0 : q (m - q m • m0) = 0 := by
      rw [map_sub, map_smul, hm0, smul_eq_mul, mul_one, sub_self]
    obtain ⟨x, hx⟩ := (hiq _).mp h0
    exact ⟨x, by rw [hx]; abel⟩
  have hredm : ∀ m, ∃ x, red m = k (q m) • w0 + k x • v0 := fun m => by
    obtain ⟨x, hx⟩ := decomp m
    refine ⟨x, ?_⟩
    conv_lhs => rw [hx]
    rw [map_add, map_smulₛₗ, hredi]
  have htv : ∀ g, tau g v0 = k (alpha g) • v0 := fun g => by
    rw [hv0, ← hred, hrho_i, mul_one, hredi]
  have hpj : ∀ x, p (j x) = 0 := fun x => (hjp _).mpr ⟨x, rfl⟩
  have hj1 : j 1 ≠ 0 := by
    intro h
    have : j 1 = j 0 := by rw [h, map_zero]
    exact one_ne_zero (hj_inj this)
  -- Claim A: p v0 = 0
  have hA : p v0 = 0 := by
    by_contra hc
    have hal : ∀ g, k (alpha g) = 1 := fun g => by
      have h1 := hp g v0
      rw [htv, map_smul, smul_eq_mul] at h1
      have h2 : (k (alpha g) - 1) * p v0 = 0 := by rw [sub_mul, h1, one_mul, sub_self]
      rcases mul_eq_zero.mp h2 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hc
    obtain ⟨g, hgI, hg⟩ := hchi
    obtain ⟨xg, hxg⟩ := decomp (rho g m0)
    have hqg : q (rho g m0) = 1 := by rw [hq, hm0, mul_one, hphiI g hgI]
    rw [hqg, one_smul] at hxg
    have htw : tau g w0 = w0 + k xg • v0 := by
      rw [hw0, ← hred, hxg, map_add, hredi]
    obtain ⟨m1, hm1⟩ := hred_surj (j 1)
    obtain ⟨y, hy⟩ := hredm m1
    rw [hm1] at hy
    have e1 : tau g (j 1) = chi g • j 1 := by
      rw [htau_j, mul_one, ← map_smul, smul_eq_mul, mul_one]
    have e2 : tau g (j 1) = j 1 + (k (q m1) * k xg) • v0 := by
      rw [hy, map_add, map_smul, map_smul, htw, htv, hal, one_smul, smul_add, mul_smul]
      abel
    have e3 : (chi g - 1) • j 1 = (k (q m1) * k xg) • v0 := by
      rw [sub_smul, one_smul, ← e1, e2]; abel
    have e4 := congrArg p e3
    rw [map_smul, map_smul, hpj, smul_zero, smul_eq_mul] at e4
    have e5 : k (q m1) * k xg = 0 := by
      rcases mul_eq_zero.mp e4.symm with h | h
      · exact h
      · exact absurd h hc
    rw [e5, zero_smul] at e3
    rcases smul_eq_zero.mp e3 with h | h
    · exact hg (sub_eq_zero.mp h)
    · exact hj1 h
  obtain ⟨a, ha⟩ := (hjp v0).mp hA
  -- b := p w0
  have hpred : ∀ m, p (red m) = p w0 * k (q m) := fun m => by
    obtain ⟨x, hx⟩ := hredm m
    rw [hx, map_add, map_smul, map_smul, hA, smul_zero, add_zero, smul_eq_mul, mul_comm]
  obtain ⟨u, hu⟩ := hp_surj 1
  obtain ⟨mu, hmu⟩ := hred_surj u
  have hb : p w0 ≠ 0 := by
    intro h
    have := hpred mu
    rw [hmu, hu, h, zero_mul] at this
    exact one_ne_zero this
  have ha0 : a ≠ 0 := by
    intro h0
    have hv : v0 = 0 := by rw [← ha, h0, map_zero]
    obtain ⟨m1, hm1⟩ := hred_surj (j 1)
    obtain ⟨y, hy⟩ := hredm m1
    rw [hm1, hv, smul_zero, add_zero] at hy
    have := congrArg p hy
    rw [hpj, map_smul, smul_eq_mul] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · rw [h, zero_smul] at hy; exact hj1 hy
    · exact hb h
  refine ⟨?_, ?_, a, p w0, ha0, hb, ?_, ?_⟩
  · intro g
    have h1 := htv g
    rw [← ha, htau_j, ← map_smul, smul_eq_mul] at h1
    have h2 := hj_inj h1
    exact (mul_right_cancel₀ ha0 h2).symm
  · intro g
    have h1 := hpred (rho g m0)
    rw [hred, ← hw0, hp, hq, hm0, mul_one] at h1
    have h2 : p w0 * (k (phi g) - 1) = 0 := by rw [mul_sub, ← h1, mul_one, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hb
    · exact sub_eq_zero.mp h
  · intro x
    rw [hredi, ← ha, ← map_smul, smul_eq_mul, mul_comm]
  · intro m
    exact hpred m
