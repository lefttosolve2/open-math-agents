import OMAStatements.S_mo_453861

open MeasureTheory Set

noncomputable section

private lemma cos_ge_sub_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 ≤ Real.cos u := by
  have h1 : ∀ t ∈ Icc 0 u, Real.sin t ≤ t := fun t ht => Real.sin_le ht.1
  have hint1 : IntervalIntegrable Real.sin volume 0 u :=
    Real.continuous_sin.intervalIntegrable 0 u
  have hint2 : IntervalIntegrable (fun t : ℝ => t) volume 0 u :=
    continuous_id.intervalIntegrable 0 u
  have hmono := intervalIntegral.integral_mono_on hu hint1 hint2 h1
  have hsin : ∫ t in (0 : ℝ)..u, Real.sin t = 1 - Real.cos u := by
    rw [integral_sin, Real.cos_zero]
  have hid : ∫ t in (0 : ℝ)..u, t = u ^ 2 / 2 := by
    simp [integral_id]
  linarith

private lemma intervalIntegrable_inv_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun u => (1 + u)⁻¹ ^ k * g u) volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
  refine ContinuousOn.mul ?_ hg.continuousOn
  refine ContinuousOn.pow ?_ k
  refine ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn fun x hx => ?_
  linarith [hx.1]

private lemma intervalIntegrable_inv_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    IntervalIntegrable (fun u : ℝ => (1 + u)⁻¹ ^ k) volume a b := by
  simpa using intervalIntegrable_inv_pow_mul ha hab k (continuous_const (y := (1 : ℝ)))

private lemma tail_integral_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * ∫ u in a..b, (1 + u)⁻¹ ^ 3 * |Real.sin u| ≤ (1 + a)⁻¹ ^ 2 := by
  have hmono : ∫ u in a..b, (1 + u)⁻¹ ^ 3 * |Real.sin u| ≤ ∫ u in a..b, (1 + u)⁻¹ ^ 3 := by
    refine intervalIntegral.integral_mono_on hab
      (intervalIntegrable_inv_pow_mul ha hab 3 Real.continuous_sin.abs)
      (intervalIntegrable_inv_pow ha hab 3) fun u hu => ?_
    have hu0 : 0 ≤ u := le_trans ha hu.1
    have hnn : 0 ≤ (1 + u)⁻¹ ^ 3 := by positivity
    simpa using mul_le_of_le_one_right hnn (Real.abs_sin_le_one u)
  have hftc : ∫ u in a..b, (1 + u)⁻¹ ^ 3 = (1 + a)⁻¹ ^ 2 / 2 - (1 + b)⁻¹ ^ 2 / 2 := by
    let F : ℝ → ℝ := fun u => -(1 / (1 + u)) ^ 2 / 2
    have hderiv : ∀ u ∈ uIcc a b, HasDerivAt F ((1 + u)⁻¹ ^ 3) u := by
      intro u hu
      have hu0 : 0 ≤ u := le_trans ha (Set.uIcc_of_le hab ▸ hu).1
      have hpos : (1 + u) ≠ 0 := by linarith
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      have h2 : HasDerivAt (fun x : ℝ => 1 / (1 + x)) ((0 * (1 + u) - 1 * 1) / (1 + u) ^ 2) u :=
        (hasDerivAt_const u 1).div h1 hpos
      have h3 : HasDerivAt (fun x : ℝ => (1 / (1 + x)) ^ 2)
          (2 * (1 / (1 + u)) ^ 1 * ((0 * (1 + u) - 1 * 1) / (1 + u) ^ 2)) u := h2.pow 2
      have h4 := (h3.neg).div_const 2
      have hEq : -(2 * (1 / (1 + u)) ^ 1 * ((0 * (1 + u) - 1 * 1) / (1 + u) ^ 2)) / 2 =
          (1 / (1 + u)) ^ 3 := by
        field_simp [hpos]
        ring
      rw [← one_div]
      exact hEq ▸ h4
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_inv_pow ha hab 3)
    dsimp [F] at hres
    simp only [one_div] at hres
    linarith
  have hposb : 0 ≤ (1 + b)⁻¹ ^ 2 / 2 := by positivity
  linarith

private lemma ibp_cos_kernel {L : ℝ} (hL : 0 ≤ L) :
    ∫ u in (0 : ℝ)..L, (1 + u)⁻¹ ^ 2 * Real.cos u =
      (1 + L)⁻¹ ^ 2 * Real.sin L + 2 * ∫ u in (0 : ℝ)..L, (1 + u)⁻¹ ^ 3 * Real.sin u := by
  let F : ℝ → ℝ := fun u => (1 / (1 + u)) ^ 2 * Real.sin u
  have hderiv : ∀ u ∈ uIcc 0 L,
      HasDerivAt F ((1 + u)⁻¹ ^ 2 * Real.cos u - 2 * ((1 + u)⁻¹ ^ 3 * Real.sin u)) u := by
    intro u hu
    have hu0 : 0 ≤ u := (Set.uIcc_of_le hL ▸ hu).1
    have hpos : 1 + u ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => (1 / (1 + x)) ^ 2)
        (2 * (1 / (1 + u)) ^ 1 * ((0 * (1 + u) - 1 * 1) / (1 + u) ^ 2)) u :=
      ((hasDerivAt_const u 1).div ((hasDerivAt_id u).const_add 1) hpos).pow 2
    have h2 : HasDerivAt Real.sin (Real.cos u) u := Real.hasDerivAt_sin u
    have h3 := h1.mul h2
    have hEq : (2 * (1 / (1 + u)) ^ 1 * ((0 * (1 + u) - 1 * 1) / (1 + u) ^ 2)) * Real.sin u +
        (1 / (1 + u)) ^ 2 * Real.cos u =
        (1 / (1 + u)) ^ 2 * Real.cos u - 2 * ((1 / (1 + u)) ^ 3 * Real.sin u) := by
      field_simp [hpos]
      ring
    rw [← one_div (1 + u)]
    exact hEq ▸ h3
  have hint1 := intervalIntegrable_inv_pow_mul le_rfl hL 2 Real.continuous_cos
  have hint2 := intervalIntegrable_inv_pow_mul le_rfl hL 3 Real.continuous_sin
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub (hint2.const_mul 2))
  have hadd : ∫ u in (0 : ℝ)..L, ((1 + u)⁻¹ ^ 2 * Real.cos u - 2 * ((1 + u)⁻¹ ^ 3 * Real.sin u)) =
      (∫ u in (0 : ℝ)..L, (1 + u)⁻¹ ^ 2 * Real.cos u) -
        2 * ∫ u in (0 : ℝ)..L, (1 + u)⁻¹ ^ 3 * Real.sin u := by
    rw [intervalIntegral.integral_sub hint1 (hint2.const_mul 2),
      intervalIntegral.integral_const_mul]
  dsimp [F] at hftc
  simp only [Real.sin_zero, mul_zero, sub_zero, one_div] at hftc
  linarith

private lemma three_halves_sin_lower :
    (1 : ℝ) / 5 ≤ 2 * ∫ u in (0 : ℝ)..(3 / 2 : ℝ), (1 + u)⁻¹ ^ 3 * Real.sin u := by
  have h14 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h32 : (1 / 4 : ℝ) ≤ 3 / 2 := by norm_num
  have h32pi2 : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hint0 : IntervalIntegrable (fun u => (1 + u)⁻¹ ^ 3 * Real.sin u) volume 0 (1 / 4) :=
    intervalIntegrable_inv_pow_mul le_rfl h14 3 Real.continuous_sin
  have hint1 : IntervalIntegrable (fun u => (1 + u)⁻¹ ^ 3 * Real.sin u) volume (1 / 4) (3 / 2) :=
    intervalIntegrable_inv_pow_mul h14 h32 3 Real.continuous_sin
  have hsplit1 : ∫ u in (0 : ℝ)..(3 / 2 : ℝ), (1 + u)⁻¹ ^ 3 * Real.sin u =
      (∫ u in (0 : ℝ)..(1 / 4 : ℝ), (1 + u)⁻¹ ^ 3 * Real.sin u) +
        ∫ u in (1 / 4 : ℝ)..(3 / 2 : ℝ), (1 + u)⁻¹ ^ 3 * Real.sin u :=
    (intervalIntegral.integral_add_adjacent_intervals hint0 hint1).symm
  have hpos0 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 4 : ℝ), (1 + u)⁻¹ ^ 3 * Real.sin u := by
    refine intervalIntegral.integral_nonneg h14 fun u hu => ?_
    have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [Real.pi_gt_three, hu.2])
    have hu0 : 0 ≤ u := hu.1
    positivity
  have hmid : (2 / Real.pi) * (4 / 25 : ℝ) ≤
      ∫ u in (1 / 4 : ℝ)..(3 / 2 : ℝ), (1 + u)⁻¹ ^ 3 * Real.sin u := by
    have hlow_fun : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 2),
        (2 / Real.pi) * (u * (1 + u)⁻¹ ^ 3) ≤ (1 + u)⁻¹ ^ 3 * Real.sin u := by
      intro u hu
      have hsin : (2 / Real.pi) * u ≤ Real.sin u :=
        Real.mul_le_sin (by linarith [hu.1]) (le_trans hu.2 h32pi2)
      have hnn : 0 ≤ (1 + u)⁻¹ ^ 3 := by
        have hu0 : 0 ≤ u := by linarith [hu.1]
        positivity
      calc (2 / Real.pi) * (u * (1 + u)⁻¹ ^ 3) = (1 + u)⁻¹ ^ 3 * ((2 / Real.pi) * u) := by ring
        _ ≤ (1 + u)⁻¹ ^ 3 * Real.sin u := mul_le_mul_of_nonneg_left hsin hnn
    have hint_lin : IntervalIntegrable (fun u => u * (1 + u)⁻¹ ^ 3) volume (1 / 4) (3 / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc h32 ?_
      refine continuous_id.continuousOn.mul ?_
      refine ContinuousOn.pow (ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn ?_) 3
      intro x hx
      have hx0 : 0 ≤ x := by linarith [hx.1]
      change (1 : ℝ) + x ≠ 0
      linarith
    have hmono := intervalIntegral.integral_mono_on h32 (hint_lin.const_mul (2 / Real.pi)) hint1 hlow_fun
    rw [intervalIntegral.integral_const_mul] at hmono
    have hcalc : ∫ u in (1 / 4 : ℝ)..(3 / 2 : ℝ), u * (1 + u)⁻¹ ^ 3 = 4 / 25 := by
      let F : ℝ → ℝ := fun u => -(1 + 2 * u) / (2 * (1 + u) ^ 2)
      have hderiv : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 2), HasDerivAt F (u * (1 + u)⁻¹ ^ 3) u := by
        intro u hu
        have hu0 : 0 ≤ u := by linarith [(Set.uIcc_of_le h32 ▸ hu).1]
        have hpos : 1 + u ≠ 0 := by linarith
        have hn : HasDerivAt (fun x : ℝ => -(1 + 2 * x)) (-2) u := by
          have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 u := by
            simpa using ((hasDerivAt_id u).const_mul 2).const_add 1
          exact h1.neg
        have hd : HasDerivAt (fun x : ℝ => 2 * (1 + x) ^ 2) (2 * (2 * (1 + u) ^ 1 * 1)) u :=
          (((hasDerivAt_id u).const_add 1).pow 2).const_mul 2
        have hq := hn.div hd (by positivity)
        have hEq : ((-2) * (2 * (1 + u) ^ 2) - -(1 + 2 * u) * (2 * (2 * (1 + u) ^ 1 * 1))) /
            (2 * (1 + u) ^ 2) ^ 2 = u * (1 / (1 + u)) ^ 3 := by
          field_simp [hpos]
          ring
        rw [← one_div (1 + u)]
        exact hEq ▸ hq
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lin
      dsimp [F] at hftc
      linarith
    rw [hcalc] at hmono
    exact hmono
  have hpi_bd : (1 : ℝ) / 5 ≤ 2 * ((2 / Real.pi) * (4 / 25 : ℝ)) := by
    have hpi_lt : Real.pi < 16 / 5 := by linarith [Real.pi_lt_d2]
    rw [show (2 : ℝ) * ((2 / Real.pi) * (4 / 25 : ℝ)) = 16 / (25 * Real.pi) by ring]
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

private lemma mid_sin_lower :
    (1 : ℝ) / 5 ≤ 2 * ∫ u in (0 : ℝ)..Real.pi, (1 + u)⁻¹ ^ 3 * Real.sin u := by
  have h32pi : (3 / 2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hint1 : IntervalIntegrable (fun u => (1 + u)⁻¹ ^ 3 * Real.sin u) volume 0 (3 / 2) :=
    intervalIntegrable_inv_pow_mul le_rfl (by norm_num) 3 Real.continuous_sin
  have hint2 : IntervalIntegrable (fun u => (1 + u)⁻¹ ^ 3 * Real.sin u) volume (3 / 2) Real.pi :=
    intervalIntegrable_inv_pow_mul (by norm_num) h32pi 3 Real.continuous_sin
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hpos2 : 0 ≤ ∫ u in (3 / 2 : ℝ)..Real.pi, (1 + u)⁻¹ ^ 3 * Real.sin u := by
    refine intervalIntegral.integral_nonneg h32pi fun u hu => ?_
    have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) hu.2
    have hu0 : 0 ≤ u := by linarith [hu.1]
    positivity
  linarith [three_halves_sin_lower]

private lemma kernel_integral_lower {L : ℝ} (hL : 1 / 3 ≤ L) :
    (3 : ℝ) / 40 ≤ ∫ u in (0 : ℝ)..L, (1 + u)⁻¹ ^ 2 * Real.cos u := by
  have hL0 : 0 ≤ L := by linarith
  by_cases h1 : L ≤ Real.pi / 2
  · have h13 : (0 : ℝ) ≤ 1 / 3 := by norm_num
    have hint1 : IntervalIntegrable (fun u => (1 + u)⁻¹ ^ 2 * Real.cos u) volume 0 (1 / 3) :=
      intervalIntegrable_inv_pow_mul le_rfl h13 2 Real.continuous_cos
    have hint2 : IntervalIntegrable (fun u => (1 + u)⁻¹ ^ 2 * Real.cos u) volume (1 / 3) L :=
      intervalIntegrable_inv_pow_mul h13 hL 2 Real.continuous_cos
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have htail : 0 ≤ ∫ u in (1 / 3 : ℝ)..L, (1 + u)⁻¹ ^ 2 * Real.cos u := by
      refine intervalIntegral.integral_nonneg hL fun u hu => ?_
      have hcos : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, hu.1], le_trans hu.2 h1⟩
      positivity
    have hhead : (3 : ℝ) / 40 ≤ ∫ u in (0 : ℝ)..(1 / 3 : ℝ), (1 + u)⁻¹ ^ 2 * Real.cos u := by
      have hpt : ∀ u ∈ Icc (0 : ℝ) (1 / 3),
          (17 : ℝ) / 32 ≤ (1 + u)⁻¹ ^ 2 * Real.cos u := by
        intro u hu
        have hcos1 : (17 : ℝ) / 18 ≤ Real.cos u := by
          have hsq : u ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
          linarith [cos_ge_sub_sq_div_two hu.1]
        have hu0 : 0 ≤ u := hu.1
        have hinv : (9 : ℝ) / 16 ≤ (1 + u)⁻¹ ^ 2 := by
          have h1u : (1 + u) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
          rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
          nlinarith
        nlinarith
      have hmono := intervalIntegral.integral_mono_on h13
        (continuous_const.intervalIntegrable 0 (1 / 3)) hint1 hpt
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      linarith
    linarith
  · push Not at h1
    rw [ibp_cos_kernel hL0]
    by_cases h2 : L ≤ Real.pi
    · have hsinL : 0 ≤ (1 + L)⁻¹ ^ 2 * Real.sin L := by
        have hs : 0 ≤ Real.sin L := Real.sin_nonneg_of_nonneg_of_le_pi hL0 h2
        positivity
      have h32L : (3 / 2 : ℝ) ≤ L := by linarith [Real.pi_gt_three]
      have hint_a : IntervalIntegrable (fun u => (1 + u)⁻¹ ^ 3 * Real.sin u) volume 0 (3 / 2) :=
        intervalIntegrable_inv_pow_mul le_rfl (by norm_num) 3 Real.continuous_sin
      have hint_b : IntervalIntegrable (fun u => (1 + u)⁻¹ ^ 3 * Real.sin u) volume (3 / 2) L :=
        intervalIntegrable_inv_pow_mul (by norm_num) h32L 3 Real.continuous_sin
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_a hint_b).symm
      have hb : 0 ≤ ∫ u in (3 / 2 : ℝ)..L, (1 + u)⁻¹ ^ 3 * Real.sin u := by
        refine intervalIntegral.integral_nonneg h32L fun u hu => ?_
        have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (le_trans hu.2 h2)
        have hu0 : 0 ≤ u := by linarith [hu.1]
        positivity
      linarith [three_halves_sin_lower]
    · push Not at h2
      have hpiL : Real.pi ≤ L := h2.le
      have hint0pi := intervalIntegrable_inv_pow_mul le_rfl Real.pi_pos.le 3 Real.continuous_sin
      have hintpiL := intervalIntegrable_inv_pow_mul Real.pi_pos.le hpiL 3 Real.continuous_sin
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint0pi hintpiL).symm
      have hterm1 : -((1 + Real.pi)⁻¹ ^ 2) ≤ (1 + L)⁻¹ ^ 2 * Real.sin L := by
        have h1 : |(1 + L)⁻¹ ^ 2 * Real.sin L| ≤ (1 + L)⁻¹ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one L)
        have h2' : (1 + L)⁻¹ ^ 2 ≤ (1 + Real.pi)⁻¹ ^ 2 := by
          rw [inv_pow, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
        linarith [(abs_le.mp h1).1]
      have hterm3 : -((1 + Real.pi)⁻¹ ^ 2) ≤ 2 * ∫ u in Real.pi..L, (1 + u)⁻¹ ^ 3 * Real.sin u := by
        have hneg : -(∫ u in Real.pi..L, (1 + u)⁻¹ ^ 3 * |Real.sin u|) ≤
            ∫ u in Real.pi..L, (1 + u)⁻¹ ^ 3 * Real.sin u := by
          have hm : ∫ u in Real.pi..L, -((1 + u)⁻¹ ^ 3 * |Real.sin u|) ≤
              ∫ u in Real.pi..L, (1 + u)⁻¹ ^ 3 * Real.sin u := by
            refine intervalIntegral.integral_mono_on hpiL
              (intervalIntegrable_inv_pow_mul Real.pi_pos.le hpiL 3 Real.continuous_sin.abs).neg
              hintpiL fun u hu => ?_
            have hu0 : 0 ≤ u := by linarith [hu.1, Real.pi_pos]
            have hnn : 0 ≤ (1 + u)⁻¹ ^ 3 := by positivity
            linarith [neg_abs_le (Real.sin u), mul_le_mul_of_nonneg_left (neg_abs_le (Real.sin u)) hnn]
          simpa [intervalIntegral.integral_neg] using hm
        linarith [tail_integral_bound Real.pi_pos.le hpiL]
      have hpi_bd : (1 + Real.pi)⁻¹ ^ 2 ≤ 1 / 16 := by
        have hpi3 : (4 : ℝ) ≤ 1 + Real.pi := by linarith [Real.pi_gt_three]
        rw [inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
        nlinarith
      linarith [mid_sin_lower]

private lemma continuous_K_one (l : ℝ) (hl : 1 < l) :
    Continuous (fun p : ℝ × ℝ => OMA.S_mo_453861.K l p.1 p.2) := by
  unfold OMA.S_mo_453861.K
  refine Continuous.mul ?_ (Complex.continuous_exp.comp ?_)
  · refine Complex.continuous_ofReal.comp ?_ |>.inv₀ fun p => ?_
    · refine ((continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_snd).abs)).pow 2)
    · have hpos : 0 < 1 + l * |p.1 - p.2| := by positivity
      exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
  · exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_fst.sub continuous_snd).abs)).mul continuous_const

theorem OMA.solution : type_of% @OMA.S_mo_453861.main := by
  refine ⟨1 / 20, by norm_num, fun l hl => ⟨fun _ => 1, measurable_const, fun _ => by norm_num, ?_⟩⟩
  have hl0 : 0 < l := by linarith
  have hcont_xy : Continuous (fun p : ℝ × ℝ => OMA.S_mo_453861.K l p.1 p.2) := continuous_K_one l hl
  have hcont_I : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1) := by
    simpa only [mul_one] using
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_xy 0 1
  have hcont_norm : Continuous (fun x : ℝ => ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖) :=
    hcont_I.norm
  have h01 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h12 : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
  have h23 : (2 / 3 : ℝ) ≤ 1 := by norm_num
  have hint_01 : IntervalIntegrable (fun x : ℝ => ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖)
      volume 0 (1 / 3) := hcont_norm.intervalIntegrable _ _
  have hint_12 : IntervalIntegrable (fun x : ℝ => ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖)
      volume (1 / 3) (2 / 3) := hcont_norm.intervalIntegrable _ _
  have hint_23 : IntervalIntegrable (fun x : ℝ => ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖)
      volume (2 / 3) 1 := hcont_norm.intervalIntegrable _ _
  have hsplit_all : ∫ x in (0 : ℝ)..1, ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖ =
      (∫ x in (0 : ℝ)..(1 / 3 : ℝ), ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖) +
      (∫ x in (1 / 3 : ℝ)..(2 / 3 : ℝ), ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖) +
      (∫ x in (2 / 3 : ℝ)..1, ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_01.trans hint_12) hint_23,
      ← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12]
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 3 : ℝ), ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖ :=
    intervalIntegral.integral_nonneg h01 fun _ _ => norm_nonneg _
  have hnn3 : 0 ≤ ∫ x in (2 / 3 : ℝ)..1, ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖ :=
    intervalIntegral.integral_nonneg h23 fun _ _ => norm_nonneg _
  have hmid_pt : ∀ x ∈ Icc (1 / 3 : ℝ) (2 / 3),
      (3 : ℝ) / 20 / l ≤ ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖ := by
    intro x hx
    have hre_le : (∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1).re ≤
        ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖ := Complex.re_le_norm _
    have hint_K : IntervalIntegrable (fun y => OMA.S_mo_453861.K l x y) volume 0 1 :=
      (hcont_xy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    have hre_comm : (∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1).re =
        ∫ y in (0 : ℝ)..1, (OMA.S_mo_453861.K l x y).re := by
      simpa only [mul_one, Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hint_K).symm
    have hK_re : ∀ y : ℝ, (OMA.S_mo_453861.K l x y).re =
        (1 + l * |x - y|)⁻¹ ^ 2 * Real.cos (l * |x - y|) := by
      intro y
      unfold OMA.S_mo_453861.K
      rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re]
      simp [inv_pow]
    have hre_split : ∫ y in (0 : ℝ)..1, (OMA.S_mo_453861.K l x y).re =
        (∫ y in (0 : ℝ)..x, (1 + l * (x - y))⁻¹ ^ 2 * Real.cos (l * (x - y))) +
        (∫ y in x..1, (1 + l * (y - x))⁻¹ ^ 2 * Real.cos (l * (y - x))) := by
      have hint_re : IntervalIntegrable (fun y => (OMA.S_mo_453861.K l x y).re) volume 0 1 :=
        Complex.continuous_re.comp (hcont_xy.comp (continuous_const.prodMk continuous_id))
          |>.intervalIntegrable 0 1
      have h0x : IntervalIntegrable (fun y => (OMA.S_mo_453861.K l x y).re) volume 0 x :=
        Complex.continuous_re.comp (hcont_xy.comp (continuous_const.prodMk continuous_id))
          |>.intervalIntegrable 0 x
      have hx1 : IntervalIntegrable (fun y => (OMA.S_mo_453861.K l x y).re) volume x 1 :=
        Complex.continuous_re.comp (hcont_xy.comp (continuous_const.prodMk continuous_id))
          |>.intervalIntegrable x 1
      rw [← intervalIntegral.integral_add_adjacent_intervals h0x hx1]
      congr 1
      · refine intervalIntegral.integral_congr fun y hy => ?_
        have hy' : y ∈ Icc 0 x := by rwa [Set.uIcc_of_le (by linarith [hx.1])] at hy
        rw [hK_re y, abs_of_nonneg (sub_nonneg.mpr hy'.2)]
      · refine intervalIntegral.integral_congr fun y hy => ?_
        have hy' : y ∈ Icc x 1 := by rwa [Set.uIcc_of_le (by linarith [hx.2])] at hy
        rw [hK_re y, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy'.1)]
    have hleft_sub : ∫ y in (0 : ℝ)..x, (1 + l * (x - y))⁻¹ ^ 2 * Real.cos (l * (x - y)) =
        l⁻¹ * ∫ u in (0 : ℝ)..(l * x), (1 + u)⁻¹ ^ 2 * Real.cos u := by
      let g : ℝ → ℝ := fun u => (1 + u)⁻¹ ^ 2 * Real.cos u
      change ∫ y in (0 : ℝ)..x, g (l * (x - y)) = _
      rw [intervalIntegral.integral_comp_sub_left (fun t => g (l * t)) x, sub_self, sub_zero,
        intervalIntegral.integral_comp_mul_left g hl0.ne', mul_zero, smul_eq_mul]
    have hright_sub : ∫ y in x..1, (1 + l * (y - x))⁻¹ ^ 2 * Real.cos (l * (y - x)) =
        l⁻¹ * ∫ u in (0 : ℝ)..(l * (1 - x)), (1 + u)⁻¹ ^ 2 * Real.cos u := by
      let g : ℝ → ℝ := fun u => (1 + u)⁻¹ ^ 2 * Real.cos u
      change ∫ y in x..1, g (l * (y - x)) = _
      rw [intervalIntegral.integral_comp_sub_right (fun t => g (l * t)) x, sub_self,
        intervalIntegral.integral_comp_mul_left g hl0.ne', mul_zero, smul_eq_mul]
    have hlx : 1 / 3 ≤ l * x := by nlinarith [hx.1]
    have hl1x : 1 / 3 ≤ l * (1 - x) := by nlinarith [hx.2]
    have hg1 := kernel_integral_lower hlx
    have hg2 := kernel_integral_lower hl1x
    have hinv_pos : 0 < l⁻¹ := inv_pos.mpr hl0
    have hcomb : (3 : ℝ) / 20 / l ≤ (∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1).re := by
      rw [hre_comm, hre_split, hleft_sub, hright_sub]
      rw [div_eq_mul_inv, mul_comm ((3 : ℝ) / 20) l⁻¹, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le
    exact le_trans hcomb hre_le
  have hmid_int : (1 : ℝ) / 20 / l ≤
      ∫ x in (1 / 3 : ℝ)..(2 / 3 : ℝ), ‖∫ y in (0 : ℝ)..1, OMA.S_mo_453861.K l x y * 1‖ := by
    have hmono := intervalIntegral.integral_mono_on h12
      (continuous_const.intervalIntegrable (1 / 3) (2 / 3)) hint_12 hmid_pt
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hEq : (2 / 3 - 1 / 3 : ℝ) * (3 / 20 / l) = 1 / 20 / l := by ring
    linarith
  linarith

end
