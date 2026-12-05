import OMAStatements.S_mo_467688

open Set OMA.S_mo_467688

theorem OMA.solution : type_of% @OMA.S_mo_467688.main := by
  intro a d g c k ha hd hg hc hk
  suffices hopt : (∀ x > 0, (∀ y > 0, score a d g c k y ≤ score a d g c k x) ↔
      OMA.S_mo_467688.residual a d g c k x = 0) ∧
      ((∃! x : ℝ, 0 < x ∧ OMA.S_mo_467688.residual a d g c k x = 0) ↔ d < a * c * k) by
    refine ⟨hopt.1, hopt.2, ?_⟩
    intro hc' x hx
    let b : ℝ := 1 + c * x
    have hb : 1 < b := by dsimp [b]; linarith [mul_pos hc' hx]
    have hb0 : 0 < b := zero_lt_one.trans hb
    let t := b ^ (-(1 / 4) : ℝ)
    have hpow (n : ℕ) : t ^ n = b ^ ((-(1 / 4) : ℝ) * n) := by
      rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
    have ht4 : t ^ 4 = b⁻¹ := by rw [hpow]; norm_num [Real.rpow_neg_one]
    have ht5 : t ^ 5 = b ^ (-(1 / 4 : ℝ) - 1) := by rw [hpow]; congr 1 <;> norm_num
    have ht16 : t ^ 16 = b ^ (-(4 : ℝ)) := by rw [hpow]; congr 1 <;> norm_num
    have ht20 : t ^ 20 = b ^ (-(4 : ℝ) - 1) := by rw [hpow]; congr 1 <;> norm_num
    refine ⟨t, ⟨Real.rpow_pos_of_pos hb0 _, Real.rpow_lt_one_of_one_lt_of_neg hb (by norm_num)⟩,
      ?_, ?_, ?_⟩
    · change t ^ 4 * b = 1
      rw [ht4, inv_mul_cancel₀ hb0.ne']
    · unfold OMA.S_mo_467688.residual gain
      change (d + g * (1 - t)) ^ 2 - a * d * c * (1 / 4) * b ^ (-(1 / 4 : ℝ) - 1) = _
      rw [ht5]
      ring
    · unfold OMA.S_mo_467688.residual gain
      change (d + g * (1 - b ^ (-(4 : ℝ)))) ^ 2 - a * d * c * 4 * b ^ (-(4 : ℝ) - 1) = _
      rw [ht16, ht20]
  rcases hc.eq_or_lt with hc0 | hc
  · subst c
    constructor
    · intro x hx
      simp only [score, gain, zero_mul, add_zero, Real.one_rpow, sub_self, mul_zero,
        zero_div, zero_sub, OMA.S_mo_467688.residual]
      constructor
      · intro h
        have := h (x / 2) (by positivity)
        linarith
      · intro h
        nlinarith
    · have h : ¬ ∃! x : ℝ, 0 < x ∧ OMA.S_mo_467688.residual a d g 0 k x = 0 := by
        rintro ⟨x, ⟨_, hx⟩, _⟩
        simp [OMA.S_mo_467688.residual, gain, hd.ne'] at hx
      simpa [h] using hd.le
  let B (x : ℝ) : ℝ := 1 + c * x
  let D (x : ℝ) : ℝ := d + g * gain c k x
  let K : ℝ := a * d * c * k
  let H := OMA.S_mo_467688.residual a d g c k
  let F := score a d g c k
  have hK : 0 < K := by positivity
  have hB {x : ℝ} (hx : 0 ≤ x) : 1 ≤ B x := by dsimp [B]; linarith [mul_nonneg hc.le hx]
  have hBp {x : ℝ} (hx : 0 ≤ x) : 0 < B x := zero_lt_one.trans_le (hB hx)
  have hG {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gain c k x :=
    sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (hB hx) (by linarith))
  have hD {x : ℝ} (hx : 0 ≤ x) : d ≤ D x := by dsimp [D]; linarith [mul_nonneg hg (hG hx)]
  have hDp {x : ℝ} (hx : 0 ≤ x) : 0 < D x := hd.trans_le (hD hx)
  have hBm : StrictMono B := fun x y hxy => by dsimp [B]; linarith [mul_lt_mul_of_pos_left hxy hc]
  have hHm : StrictMonoOn H (Ici 0) := by
    intro x hx y hy hxy
    have hgain : gain c k x ≤ gain c k y := by
      apply sub_le_sub_left
      exact Real.rpow_le_rpow_of_nonpos (hBp hx) (hBm hxy).le (by linarith)
    have hden : D x ≤ D y := add_le_add_right (mul_le_mul_of_nonneg_left hgain hg) d
    have hpow := pow_le_pow_left₀ (hDp hx).le hden 2
    have hnum : B y ^ (-k - 1) < B x ^ (-k - 1) :=
      Real.rpow_lt_rpow_of_neg (hBp hx) (hBm hxy) (by linarith)
    exact (sub_lt_sub_left (mul_lt_mul_of_pos_left hnum hK) _).trans_le
      (sub_le_sub_right hpow _)
  have hderiv {x : ℝ} (hx : 0 ≤ x) :
      HasDerivAt F (- H x / D x ^ 2) x := by
    have hbase : HasDerivAt B c x := by
      simpa [B] using ((hasDerivAt_id x).const_mul c).const_add 1
    have hgain : HasDerivAt (gain c k) (-(c * (-k) * B x ^ (-k - 1))) x :=
      (hbase.rpow_const (Or.inl (hBp hx).ne') (p := -k)).const_sub 1
    have hden := (hgain.const_mul g).const_add d
    have hcalc := ((hgain.const_mul a).div hden (hDp hx).ne').sub (hasDerivAt_id x)
    have hcalc' : HasDerivAt F _ x := hcalc
    apply hcalc'.congr_deriv
    change _ = -(D x ^ 2 - K * B x ^ (-k - 1)) / D x ^ 2
    have hne : d + g * gain c k x ≠ 0 := (hDp hx).ne'
    dsimp [D, K]
    field_simp [hne]
    ring
  have hFc : ContinuousOn F (Ici 0) :=
    fun x hx => (hderiv hx).continuousAt.continuousWithinAt
  have h0 : H 0 = d ^ 2 - K := by simp [H, B, OMA.S_mo_467688.residual, gain, K]
  have hpos : ∃ t > 0, 0 < H t := by
    let t := (K / (d ^ 2) + 1) / c
    have ht : 0 < t := by positivity
    have hb : B t = 1 + (K / d ^ 2 + 1) := by dsimp [B, t]; field_simp [hc.ne']
    have hlt : K < d ^ 2 * B t := by rw [hb]; field_simp [hd.ne']; nlinarith
    have hpow : B t ^ (-k - 1) ≤ (B t)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (hB ht.le) (by linarith)
    have hl : K * B t ^ (-k - 1) < d ^ 2 :=
      (mul_le_mul_of_nonneg_left hpow hK.le).trans_lt (by
        rw [← div_eq_mul_inv]
        exact (div_lt_iff₀ (hBp ht.le)).mpr hlt)
    refine ⟨t, ht, ?_⟩
    change 0 < D t ^ 2 - K * B t ^ (-k - 1)
    exact sub_pos.mpr (hl.trans_le (pow_le_pow_left₀ hd.le (hD ht.le) _))
  constructor
  · intro x hx
    constructor
    · intro hmax
      have hlocal : IsLocalMax F x :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hmax y hy
      have hzero := (hderiv hx.le).deriv
      rw [hlocal.deriv_eq_zero] at hzero
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hzero.symm).resolve_right (pow_ne_zero _ (hDp hx.le).ne'))
    · intro hroot y hy
      change H x = 0 at hroot
      rcases le_total y x with hyx | hxy
      · have hmono : StrictMonoOn F (Icc 0 x) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _) (hFc.mono fun _ h => h.1) (by
            intro z hz
            rw [interior_Icc] at hz
            rw [(hderiv hz.1.le).deriv]
            exact div_pos (neg_pos.mpr (hroot ▸ hHm hz.1.le hx.le hz.2)) (pow_pos (hDp hz.1.le) 2))
        exact hmono.monotoneOn ⟨hy.le, hyx⟩ ⟨hx.le, le_rfl⟩ hyx
      · have hanti : StrictAntiOn F (Ici x) :=
          strictAntiOn_of_deriv_neg (convex_Ici _) (hFc.mono fun _ hz => hx.le.trans hz) (by
            intro z hz
            rw [interior_Ici] at hz
            rw [(hderiv (hx.trans hz).le).deriv]
            exact div_neg_of_neg_of_pos (neg_neg_of_pos (hroot ▸ hHm hx.le (hx.trans hz).le hz))
              (pow_pos (hDp (hx.trans hz).le) 2))
        exact hanti.antitoneOn (show x ∈ Ici x from le_refl x) (show y ∈ Ici x from hxy) hxy
  · constructor
    · rintro ⟨x, ⟨hx, hroot⟩, _⟩
      change H x = 0 at hroot
      have hh := hHm (show 0 ∈ Ici (0 : ℝ) from le_refl (0 : ℝ)) hx.le hx
      have hneg : H 0 < 0 := hroot ▸ hh
      rw [h0] at hneg
      dsimp [K] at hneg
      by_contra! hbound
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hbound)]
    · intro hthreshold
      have hneg : H 0 < 0 := by
        rw [h0]
        dsimp [K]
        nlinarith [mul_pos hd (sub_pos.mpr hthreshold)]
      obtain ⟨t, ht, htH⟩ := hpos
      have hcon : ContinuousOn H (Icc 0 t) := by
        have hbase : Continuous B := by dsimp [B]; fun_prop
        have hgain : ContinuousOn (gain c k) (Icc 0 t) :=
          continuousOn_const.sub (hbase.continuousOn.rpow_const fun x hx => Or.inl (hBp hx.1).ne')
        exact ((continuousOn_const.add (continuousOn_const.mul hgain)).pow 2).sub
          (continuousOn_const.mul (hbase.continuousOn.rpow_const fun x hx => Or.inl (hBp hx.1).ne'))
      obtain ⟨x, hx, hxH⟩ := intermediate_value_Icc ht.le hcon (show 0 ∈ Icc (H 0) (H t) from
        ⟨hneg.le, htH.le⟩)
      have hx0 : 0 < x := hx.1.lt_of_ne (fun h => hneg.ne (h ▸ hxH))
      exact ⟨x, ⟨hx0, hxH⟩, fun y hy =>
        hHm.injOn hy.1.le hx0.le (hy.2.trans hxH.symm)⟩
