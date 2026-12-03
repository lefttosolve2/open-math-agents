import OMAStatements.S_mo_467688

namespace OMA.X_mo_467688

open Real Set OMA.S_mo_467688

theorem base_pos {c y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) : 0 < 1 + c * y := by positivity

theorem gain_nonneg {c k y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) (hk : 0 < k) : 0 ≤ gain c k y := by
  unfold gain
  have : (1 + c * y) ^ (-k) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
  linarith

theorem den_pos {d g c k y : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c) (hy : 0 ≤ y) (hk : 0 < k) :
    0 < d + g * gain c k y := by
  have := gain_nonneg hc hy hk
  positivity

theorem hasDerivAt_gain {c k y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) :
    HasDerivAt (fun y => gain c k y) (c * k * (1 + c * y) ^ (-k - 1)) y := by
  have hu : HasDerivAt (fun y => 1 + c * y) c y := by
    simpa using ((hasDerivAt_id y).const_mul c).const_add 1
  have h := (hu.rpow_const (p := -k) (Or.inl (base_pos hc hy).ne')).const_sub 1
  exact h.congr_deriv (by ring)

theorem hasDerivAt_score {a d g c k y : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hk : 0 < k) :
    HasDerivAt (fun y => score a d g c k y)
      (-residual a d g c k y / (d + g * gain c k y) ^ 2) y := by
  have hG := hasDerivAt_gain (k := k) hc hy
  have hD := den_pos hd hg hc hy hk
  have h := (((hG.const_mul a).div ((hG.const_mul g).const_add d) hD.ne')).sub (hasDerivAt_id y)
  refine h.congr_deriv ?_
  unfold OMA.S_mo_467688.residual
  field_simp
  ring

theorem residual_zero_c {a d g k y : ℝ} (hd : 0 < d) : residual a d g 0 k y = d ^ 2 := by
  unfold OMA.S_mo_467688.residual gain
  simp

theorem residual_strictMono {a d g c k : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 < c)
    (hk : 0 < k) : StrictMonoOn (fun y => residual a d g c k y) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  simp only [mem_Ici] at hy₁ hy₂
  have hb1 := base_pos hc.le hy₁
  have hb12 : 1 + c * y₁ < 1 + c * y₂ := by nlinarith
  have e1 : (1 + c * y₂) ^ (-k) < (1 + c * y₁) ^ (-k) :=
    Real.rpow_lt_rpow_of_neg hb1 hb12 (by linarith)
  have e2 : (1 + c * y₂) ^ (-k - 1) < (1 + c * y₁) ^ (-k - 1) :=
    Real.rpow_lt_rpow_of_neg hb1 hb12 (by linarith)
  have hD1 := den_pos hd hg hc.le hy₁ hk
  have hG : gain c k y₁ ≤ gain c k y₂ := by unfold gain; linarith
  have hDD : d + g * gain c k y₁ ≤ d + g * gain c k y₂ := by nlinarith
  have hsq : (d + g * gain c k y₁) ^ 2 ≤ (d + g * gain c k y₂) ^ 2 := by nlinarith
  have hp : 0 < a * d * c * k := by positivity
  show residual a d g c k y₁ < residual a d g c k y₂
  unfold OMA.S_mo_467688.residual
  nlinarith [mul_lt_mul_of_pos_left e2 hp]

theorem residual_cont {a d g c k : ℝ} (hc : 0 ≤ c) :
    ContinuousOn (fun y => residual a d g c k y) (Ici 0) := by
  intro y hy
  have hb := (base_pos hc (mem_Ici.1 hy)).ne'
  have hu : ContinuousAt (fun y : ℝ => 1 + c * y) y := by fun_prop
  apply ContinuousAt.continuousWithinAt
  unfold OMA.S_mo_467688.residual gain
  have h1 := hu.rpow_const (p := -k) (Or.inl hb)
  have h2 := hu.rpow_const (p := -k - 1) (Or.inl hb)
  exact ((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub h1))).pow 2).sub
    (continuousAt_const.mul h2)

theorem X_main : ∀ a d g c k : ℝ, 0 < a → 0 < d → 0 ≤ g → 0 ≤ c → 0 < k →
    ((∀ x > 0, (∀ y > 0, score a d g c k y ≤ score a d g c k x) ↔
        residual a d g c k x = 0) ∧
    ((∃! x : ℝ, 0 < x ∧ residual a d g c k x = 0) ↔ d < a * c * k) ∧
    (0 < c → ∀ x > 0, ∃ t ∈ Ioo (0 : ℝ) 1, t ^ 4 * (1 + c * x) = 1 ∧
      residual a d g c (1 / 4) x = (d + g * (1 - t)) ^ 2 - a * d * c / 4 * t ^ 5 ∧
      residual a d g c 4 x = (d + g * (1 - t ^ 16)) ^ 2 - a * d * c * 4 * t ^ 20)) := by
  intro a d g c k ha hd hg hc hk
  have hS : ∀ y > 0, HasDerivAt (fun y => score a d g c k y)
      (-residual a d g c k y / (d + g * gain c k y) ^ 2) y :=
    fun y hy => hasDerivAt_score hd hg hc hy.le hk
  refine ⟨fun x hx => ⟨fun hmax => ?_, fun hR => ?_⟩, ⟨fun hex => ?_, fun hlt => ?_⟩, ?_⟩
  · -- a maximizer is a critical point
    have hloc : IsLocalMax (fun y => score a d g c k y) x := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hmax y hy
    have h0 := hloc.hasDerivAt_eq_zero (hS x hx)
    have hD := den_pos hd hg hc hx.le hk
    rw [neg_div, neg_eq_zero, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact h0
    · exact absurd h0 (pow_ne_zero 2 hD.ne')
  · -- a critical point is a maximizer
    have hc0 : 0 < c := by
      rcases hc.lt_or_eq with h | h
      · exact h
      · subst h
        rw [residual_zero_c hd] at hR
        exact absurd hR (pow_ne_zero 2 hd.ne')
    have hmono := residual_strictMono ha hd hg hc0 hk
    have hdiff : ∀ z > 0, DifferentiableAt ℝ (fun y => score a d g c k y) z :=
      fun z hz => (hS z hz).differentiableAt
    intro y hy
    rcases le_total y x with hyx | hxy
    · have hm : MonotoneOn (fun y => score a d g c k y) (Icc y x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc y x) ?_ ?_ ?_
        · exact fun z hz => (hdiff z (by linarith [hz.1])).continuousAt.continuousWithinAt
        · exact fun z hz => (hdiff z (by rw [interior_Icc] at hz; linarith [hz.1])).differentiableWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          have hz0 : 0 < z := by linarith [hz.1]
          rw [(hS z hz0).deriv]
          have hRz : residual a d g c k z < 0 := by
            have := hmono (mem_Ici.2 hz0.le) (mem_Ici.2 hx.le) hz.2
            simpa [hR] using this
          have hD := den_pos hd hg hc hz0.le hk
          apply div_nonneg (by linarith) (by positivity)
      exact hm ⟨le_refl y, hyx⟩ ⟨hyx, le_refl x⟩ hyx
    · have hm : AntitoneOn (fun y => score a d g c k y) (Icc x y) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x y) ?_ ?_ ?_
        · exact fun z hz => (hdiff z (by linarith [hz.1])).continuousAt.continuousWithinAt
        · exact fun z hz => (hdiff z (by rw [interior_Icc] at hz; linarith [hz.1])).differentiableWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          have hz0 : 0 < z := by linarith [hz.1]
          rw [(hS z hz0).deriv]
          have hRz : 0 < residual a d g c k z := by
            have := hmono (mem_Ici.2 hx.le) (mem_Ici.2 hz0.le) hz.1
            simpa [hR] using this
          have hD := den_pos hd hg hc hz0.le hk
          apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      exact hm ⟨le_refl x, hxy⟩ ⟨hxy, le_refl y⟩ hxy
  · -- a root forces d < a c k
    obtain ⟨x, ⟨hx, hR⟩, -⟩ := hex
    have hc0 : 0 < c := by
      rcases hc.lt_or_eq with h | h
      · exact h
      · subst h
        rw [residual_zero_c hd] at hR
        exact absurd hR (pow_ne_zero 2 hd.ne')
    have h0 := residual_strictMono ha hd hg hc0 hk (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx
    simp only [hR] at h0
    have hR0 : residual a d g c k 0 = d ^ 2 - a * d * c * k := by
      unfold OMA.S_mo_467688.residual gain
      simp
    rw [hR0] at h0
    nlinarith
  · -- existence and uniqueness of the root
    have hc0 : 0 < c := by
      rcases hc.lt_or_eq with h | h
      · exact h
      · subst h
        simp at hlt
        linarith
    have hmono := residual_strictMono ha hd hg hc0 hk
    have hR0 : residual a d g c k 0 = d ^ 2 - a * d * c * k := by
      unfold OMA.S_mo_467688.residual gain
      simp
    set Y := a * k / d with hY
    have hY0 : 0 < Y := by positivity
    have hRY : 0 < residual a d g c k Y := by
      have hb : 1 ≤ 1 + c * Y := by nlinarith
      have hle : (1 + c * Y) ^ (-k - 1) ≤ (1 + c * Y) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb (by linarith)
      rw [Real.rpow_neg_one] at hle
      have hD := den_pos hd hg hc hY0.le hk
      have hDd : d ≤ d + g * gain c k Y := by
        have := gain_nonneg hc hY0.le hk
        nlinarith
      have hcY : c * Y = a * c * k / d := by rw [hY]; field_simp
      have hkey : a * d * c * k * (1 + c * Y)⁻¹ < d ^ 2 := by
        rw [hcY]
        have hp : 0 < a * c * k := by positivity
        rw [show 1 + a * c * k / d = (d + a * c * k) / d by field_simp, inv_div]
        rw [show a * d * c * k * (d / (d + a * c * k)) = d ^ 2 * (a * c * k / (d + a * c * k)) by
          field_simp]
        have : a * c * k / (d + a * c * k) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        have := mul_lt_mul_of_pos_left this (pow_pos hd 2)
        linarith
      unfold OMA.S_mo_467688.residual
      have hp : 0 ≤ a * d * c * k := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hle hp]
    have hR0n : residual a d g c k 0 < 0 := by
      rw [hR0]
      have : d < a * c * k := hlt
      nlinarith
    obtain ⟨x, hxI, hx⟩ := intermediate_value_Icc hY0.le
      ((residual_cont hc).mono Icc_subset_Ici_self) ⟨hR0n.le, hRY.le⟩
    have hx0 : 0 < x := by
      rcases hxI.1.lt_or_eq with h | h
      · exact h
      · subst h
        simp at hx
        linarith
    refine ⟨x, ⟨hx0, hx⟩, fun x' ⟨hx', hR'⟩ => ?_⟩
    exact hmono.injOn (mem_Ici.2 hx'.le) (mem_Ici.2 hx0.le) (hR'.trans hx.symm)
  · -- the substitution t = (1 + c x)^(-1/4)
    intro hc0 x hx
    have hb : 1 < 1 + c * x := by nlinarith
    have hb0 : 0 ≤ 1 + c * x := by linarith
    set u := 1 + c * x with hu
    refine ⟨u ^ (-(1 / 4) : ℝ), ⟨Real.rpow_pos_of_pos (by linarith) _,
      Real.rpow_lt_one_of_one_lt_of_neg hb (by norm_num)⟩, ?_, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hb0]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp
    · unfold OMA.S_mo_467688.residual gain
      rw [← hu]
      rw [← Real.rpow_natCast (u ^ (-(1 / 4) : ℝ)) 5, ← Real.rpow_mul hb0]
      norm_num
      left
      ring
    · unfold OMA.S_mo_467688.residual gain
      rw [← hu]
      rw [← Real.rpow_natCast (u ^ (-(1 / 4) : ℝ)) 16, ← Real.rpow_mul hb0,
        ← Real.rpow_natCast (u ^ (-(1 / 4) : ℝ)) 20, ← Real.rpow_mul hb0]
      norm_num

end OMA.X_mo_467688

theorem OMA.solution : type_of% @OMA.S_mo_467688.main := OMA.X_mo_467688.X_main
