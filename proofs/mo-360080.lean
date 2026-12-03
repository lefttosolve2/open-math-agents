import OMAStatements.S_mo_360080

namespace OMA.P_mo_360080

open OMA.S_mo_360080

theorem solution :
    ∀ {R : Type*} [CommRing R] (a : R),
      let S := Localization.Away a
      let Q := R ⧸ Ideal.span {a}
      let f : R →+* S × Q := (algebraMap R S).prod (Ideal.Quotient.mk (Ideal.span {a}))
      (∀ {T : Type*} [CommRing T] (u v : S × Q →+* T), u.comp f = v.comp f → u = v) ∧
      (∀ [IsLocalRing R] [Nontrivial S] [Nontrivial Q], ¬ Function.Surjective f) := by
  intro R _ a
  dsimp only
  let S := Localization.Away a
  let Q := R ⧸ Ideal.span {a}
  let f : R →+* S × Q := (algebraMap R S).prod (Ideal.Quotient.mk (Ideal.span {a}))
  refine ⟨?_, ?_⟩
  · intro T _ u v huv
    have hfa_eq : u (f a) = v (f a) := RingHom.congr_fun huv a
    let ainv : S := IsLocalization.Away.invSelf (S := S) a
    have hainv_mul : ainv * algebraMap R S a = 1 := by
      simpa [ainv, mul_comm] using IsLocalization.Away.mul_invSelf (S := S) a
    let e1 : S × Q := (1, 0)
    let e2 : S × Q := (0, 1)
    let b : S × Q := (ainv, 0)
    have hfa_val : f a = (algebraMap R S a, 0) := by
      ext
      · rfl
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hbfa : b * f a = e1 := by
      rw [hfa_val]
      ext
      · exact hainv_mul
      · simp [b, e1]
    have hfae1 : f a * e1 = f a := by
      rw [hfa_val]
      ext <;> simp [e1]
    have hbe1 : b * e1 = b := by
      ext <;> simp [b, e1]
    have hue1_eq_ve1 : u e1 = v e1 := by
      have h1 : v e1 = v e1 * u e1 := by
        calc v e1 = v (b * f a) := by rw [hbfa]
          _ = v b * v (f a) := map_mul v b (f a)
          _ = v b * u (f a) := by rw [hfa_eq]
          _ = v b * u (f a * e1) := by rw [hfae1]
          _ = v b * (u (f a) * u e1) := by rw [map_mul]
          _ = (v b * v (f a)) * u e1 := by rw [← mul_assoc, hfa_eq]
          _ = v (b * f a) * u e1 := by rw [← map_mul]
          _ = v e1 * u e1 := by rw [hbfa]
      have h2 : u e1 = u e1 * v e1 := by
        calc u e1 = u (b * f a) := by rw [hbfa]
          _ = u b * u (f a) := map_mul u b (f a)
          _ = u b * v (f a) := by rw [hfa_eq]
          _ = u b * v (f a * e1) := by rw [hfae1]
          _ = u b * (v (f a) * v e1) := by rw [map_mul]
          _ = (u b * u (f a)) * v e1 := by rw [← mul_assoc, hfa_eq]
          _ = u (b * f a) * v e1 := by rw [← map_mul]
          _ = u e1 * v e1 := by rw [hbfa]
      rw [h2, mul_comm, ← h1]
    have hub_eq_vb : u b = v b := by
      calc u b = u (b * e1) := by rw [hbe1]
        _ = u b * u e1 := map_mul u b e1
        _ = u b * v e1 := by rw [hue1_eq_ve1]
        _ = u b * v (f a * b) := by rw [mul_comm (f a) b, hbfa]
        _ = u b * (v (f a) * v b) := by rw [map_mul]
        _ = (u b * u (f a)) * v b := by rw [← mul_assoc, hfa_eq]
        _ = u (b * f a) * v b := by rw [← map_mul]
        _ = u e1 * v b := by rw [hbfa]
        _ = v e1 * v b := by rw [hue1_eq_ve1]
        _ = v (e1 * b) := (map_mul v e1 b).symm
        _ = v b := by rw [mul_comm e1 b, hbe1]
    have hue2_eq_ve2 : u e2 = v e2 := by
      have he12 : e1 + e2 = 1 := by ext <;> simp [e1, e2]
      have h1 : u e1 + u e2 = 1 := by rw [← map_add, he12, map_one]
      have h2 : v e1 + v e2 = 1 := by rw [← map_add, he12, map_one]
      rw [hue1_eq_ve1] at h1
      exact add_left_cancel (h1.trans h2.symm)
    ext ⟨s, q⟩
    have hsplit : (s, q) = (s, 0) + (0, q) := by ext <;> simp
    rw [hsplit, map_add, map_add]
    congr 1
    · obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers a) s
      have hs_eq : s = algebraMap R S r * ainv ^ n := by
        have hpow : ainv ^ n * algebraMap R S (a ^ n) = 1 := by
          rw [map_pow, ← mul_pow, hainv_mul, one_pow]
        calc s = s * (algebraMap R S (a ^ n) * ainv ^ n) := by rw [mul_comm (algebraMap R S _), hpow, mul_one]
          _ = (s * algebraMap R S (a ^ n)) * ainv ^ n := by rw [mul_assoc]
          _ = algebraMap R S r * ainv ^ n := by rw [hs]
      have hprod : (s, (0 : Q)) = e1 * f r * b ^ n := by
        rw [hs_eq]
        ext
        · simp [e1, f, b]
        · simp [e1, b]
      have hfr : u (f r) = v (f r) := RingHom.congr_fun huv r
      rw [hprod, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        hue1_eq_ve1, hfr, hub_eq_vb]
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hprod : ((0 : S), Ideal.Quotient.mk (Ideal.span {a}) r) = e2 * f r := by
        ext <;> simp [e2, f]
      have hfr : u (f r) = v (f r) := RingHom.congr_fun huv r
      rw [hprod, map_mul, map_mul, hue2_eq_ve2, hfr]
  · intro _ _ _ hsurj
    obtain ⟨r, hr⟩ := hsurj (1, 0)
    have hr1 : algebraMap R S r = 1 := congr_arg Prod.fst hr
    have hr2 : Ideal.Quotient.mk (Ideal.span {a}) r = 0 := congr_arg Prod.snd hr
    have ha_nu : ¬ IsUnit a := by
      intro hu
      have htop : Ideal.span {a} = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span rfl) hu
      have : Subsingleton Q := by
        rw [show Q = (R ⧸ Ideal.span {a}) from rfl, htop]
        infer_instance
      exact false_of_nontrivial_of_subsingleton Q
    have hr_nu : ¬ IsUnit r := by
      have hmem : r ∈ Ideal.span {a} := Ideal.Quotient.eq_zero_iff_mem.mp hr2
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨c, rfl⟩ := hmem
      exact fun hu => ha_nu (isUnit_of_mul_isUnit_left hu)
    have h1mr_unit : IsUnit (1 - r) :=
      (IsLocalRing.isUnit_or_isUnit_one_sub_self r).resolve_left hr_nu
    have h0_unit : IsUnit (0 : S) := by
      have := h1mr_unit.map (algebraMap R S)
      rwa [map_sub, map_one, hr1, sub_self] at this
    exact not_isUnit_zero h0_unit

end OMA.P_mo_360080

theorem OMA.solution : type_of% @OMA.S_mo_360080.main := OMA.P_mo_360080.solution
