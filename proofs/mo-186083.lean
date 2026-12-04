import OMAStatements.S_mo_186083

/-!
# Proof of MathOverflow 186083

Given a nonnegative smooth normalized kernel `φ` on `[-1, 1]`, let `M ≥ 1` bound `φ` on `[-1, 1]`
and set `ε = 1 / (8 * M)`. Take `f(z) = max 0 (1 - |z| / ε) + min (1 / 2) (max 0 (z - 3))`,
which is continuous, nonnegative, and has a strict global maximum `f 0 = 1` at `0`. Because the
spike at `0` has support width `2 * ε` (contributing at most `2 * ε * M = 1 / 4` to the
mollification) while the plateau `h(z) = 1 / 2` on `[4, ∞)` is separated from the spike by
distance greater than `2`, the mollification satisfies `mollify φ f x ≤ 1 / 2` everywhere and
attains `1 / 2` at both `u = 5` and `v = 7`.
-/

-- Credit: @Oceanswave

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_186083.main := by
  intro φ hφ hφ_nonneg _hφ_supp hφ_int
  have hφ_cont : Continuous φ := hφ.continuous
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hφ_cont.continuousOn (s := Icc (-1 : ℝ) 1))
  set M : ℝ := max C 1
  have hM_ge : 1 ≤ M := le_max_right C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hφ_le : ∀ y ∈ Icc (-1 : ℝ) 1, φ y ≤ M := fun y hy =>
    calc φ y ≤ |φ y| := le_abs_self _
      _ = ‖φ y‖ := (Real.norm_eq_abs _).symm
      _ ≤ C := hC y hy
      _ ≤ M := le_max_left C 1
  set ε : ℝ := 1 / (8 * M)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 8 := by
    have h8 : (8 : ℝ) ≤ 8 * M := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h8
  let g : ℝ → ℝ := fun z => max 0 (1 - |z| / ε)
  let h : ℝ → ℝ := fun z => min (1 / 2 : ℝ) (max 0 (z - 3))
  let f : ℝ → ℝ := fun z => g z + h z
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.sub (continuous_abs.div_const ε))
  have hh_cont : Continuous h :=
    continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))
  have hf_cont : Continuous f := hg_cont.add hh_cont
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z => le_max_left _ _
  have hg_le_one : ∀ z, g z ≤ 1 := fun z =>
    max_le (by norm_num) (by have : 0 ≤ |z| / ε := div_nonneg (abs_nonneg z) hε_pos.le; linarith)
  have hg_zero_of_abs : ∀ z, ε ≤ |z| → g z = 0 := fun z hz => by
    dsimp only [g]
    refine max_eq_left ?_
    have : 1 ≤ |z| / ε := (one_le_div hε_pos).mpr hz
    linarith
  have hh_nonneg : ∀ z, 0 ≤ h z := fun z => le_min (by norm_num) (le_max_left _ _)
  have hh_le_half : ∀ z, h z ≤ 1 / 2 := fun z => min_le_left _ _
  have hh_zero_of_le : ∀ z, z ≤ 3 → h z = 0 := fun z hz => by
    dsimp only [h]
    rw [max_eq_left (by linarith)]
    norm_num
  have hh_eq_half : ∀ z, 4 ≤ z → h z = 1 / 2 := fun z hz => by
    dsimp only [h]
    rw [max_eq_right (by linarith)]
    exact min_eq_left (by linarith)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => add_nonneg (hg_nonneg x) (hh_nonneg x)
  have hf0 : f 0 = 1 := by
    have hg0 : g 0 = 1 := by dsimp only [g]; simp
    have hh0 : h 0 = 0 := hh_zero_of_le 0 (by norm_num)
    dsimp only [f]
    linarith
  have hf_lt : ∀ x ≠ 0, f x < f 0 := by
    intro x hx
    rw [hf0]
    by_cases hx3 : x ≤ 3
    · have hgx : g x < 1 := by
        dsimp only [g]
        refine max_lt zero_lt_one ?_
        have hpos : 0 < |x| / ε := div_pos (abs_pos.mpr hx) hε_pos
        linarith
      have hhx : h x = 0 := hh_zero_of_le x hx3
      dsimp only [f]
      linarith
    · have hgx : g x = 0 := hg_zero_of_abs x (by rw [abs_of_pos (by linarith)]; linarith)
      have hhx : h x ≤ 1 / 2 := hh_le_half x
      dsimp only [f]
      linarith
  have hmol_half : ∀ u : ℝ, 5 ≤ u → OMA.S_mo_186083.mollify φ f u = 1 / 2 := by
    intro u hu
    unfold OMA.S_mo_186083.mollify
    have hcongr : ∫ y in (-1 : ℝ)..1, φ y * f (u - y) = ∫ y in (-1 : ℝ)..1, φ y * (1 / 2) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      have hge4 : 4 ≤ u - y := by linarith [hy.1, hy.2]
      have hgx : g (u - y) = 0 := hg_zero_of_abs (u - y) (by
        rw [abs_of_pos (by linarith)]; linarith)
      have hhx : h (u - y) = 1 / 2 := hh_eq_half (u - y) hge4
      dsimp only [f]
      rw [hgx, hhx, zero_add]
    rw [hcongr, intervalIntegral.integral_mul_const, hφ_int, one_mul]
  have hmol_le : ∀ x : ℝ, OMA.S_mo_186083.mollify φ f x ≤ 1 / 2 := by
    intro x
    unfold OMA.S_mo_186083.mollify
    by_cases hx2 : x ≤ 2
    · have hg_shift_cont : Continuous (fun y : ℝ => g (x - y)) :=
        hg_cont.comp (continuous_const.sub continuous_id)
      have hleM : ∫ y in (-1 : ℝ)..1, φ y * f (x - y) ≤ ∫ y in (-1 : ℝ)..1, M * g (x - y) := by
        refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
          ((hφ_cont.mul (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable (-1) 1)
          ((continuous_const.mul hg_shift_cont).intervalIntegrable (-1) 1) fun y hy => ?_
        have hh0 : h (x - y) = 0 := hh_zero_of_le (x - y) (by linarith [hy.1, hy.2])
        dsimp only [f]
        rw [hh0, add_zero]
        exact mul_le_mul_of_nonneg_right (hφ_le y hy) (hg_nonneg (x - y))
      set a : ℝ := min (-1) (x - ε)
      set b : ℝ := max 1 (x + ε)
      have ha_le : a ≤ x - ε := min_le_right _ _
      have hx_le : x - ε ≤ x + ε := by linarith
      have hb_ge : x + ε ≤ b := le_max_right _ _
      have hstep1 : ∫ y in (-1 : ℝ)..1, g (x - y) ≤ ∫ y in a..b, g (x - y) :=
        intervalIntegral.integral_mono_interval (min_le_left _ _) (by norm_num) (le_max_left _ _)
          (Filter.Eventually.of_forall fun y => hg_nonneg (x - y))
          (hg_shift_cont.intervalIntegrable a b)
      have hsplit1 : ∫ y in a..(x + ε), g (x - y) =
          (∫ y in a..(x - ε), g (x - y)) + ∫ y in (x - ε)..(x + ε), g (x - y) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_shift_cont.intervalIntegrable a (x - ε))
          (hg_shift_cont.intervalIntegrable (x - ε) (x + ε))).symm
      have hsplit2 : ∫ y in a..b, g (x - y) =
          (∫ y in a..(x + ε), g (x - y)) + ∫ y in (x + ε)..b, g (x - y) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_shift_cont.intervalIntegrable a (x + ε))
          (hg_shift_cont.intervalIntegrable (x + ε) b)).symm
      have hleft0 : ∫ y in a..(x - ε), g (x - y) = 0 := by
        trans ∫ _ in a..(x - ε), (0 : ℝ)
        · refine intervalIntegral.integral_congr fun y hy => ?_
          rw [uIcc_of_le ha_le] at hy
          exact hg_zero_of_abs (x - y) (by rw [abs_of_nonneg (by linarith [hy.2])]; linarith [hy.2])
        · simp
      have hright0 : ∫ y in (x + ε)..b, g (x - y) = 0 := by
        trans ∫ _ in (x + ε)..b, (0 : ℝ)
        · refine intervalIntegral.integral_congr fun y hy => ?_
          rw [uIcc_of_le hb_ge] at hy
          exact hg_zero_of_abs (x - y) (by rw [abs_of_nonpos (by linarith [hy.1])]; linarith [hy.1])
        · simp
      have hmid : ∫ y in (x - ε)..(x + ε), g (x - y) ≤ 2 * ε := by
        calc ∫ y in (x - ε)..(x + ε), g (x - y)
            ≤ ∫ _ in (x - ε)..(x + ε), (1 : ℝ) :=
              intervalIntegral.integral_mono_on hx_le
                (hg_shift_cont.intervalIntegrable (x - ε) (x + ε))
                ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable _ _)
                fun y _ => hg_le_one (x - y)
          _ = 2 * ε := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
              ring
      have hg_int : ∫ y in (-1 : ℝ)..1, g (x - y) ≤ 2 * ε := by linarith
      have hMε : M * (2 * ε) = 1 / 4 := by
        dsimp only [ε]
        have hM_ne : M ≠ 0 := hM_pos.ne'
        calc M * (2 * (1 / (8 * M))) = (1 / 4) * (M / M) := by ring
          _ = 1 / 4 := by rw [div_self hM_ne, mul_one]
      calc ∫ y in (-1 : ℝ)..1, φ y * f (x - y)
          ≤ ∫ y in (-1 : ℝ)..1, M * g (x - y) := hleM
        _ = M * ∫ y in (-1 : ℝ)..1, g (x - y) := intervalIntegral.integral_const_mul M _
        _ ≤ M * (2 * ε) := mul_le_mul_of_nonneg_left hg_int hM_pos.le
        _ ≤ 1 / 2 := by linarith
    · calc ∫ y in (-1 : ℝ)..1, φ y * f (x - y)
          ≤ ∫ y in (-1 : ℝ)..1, φ y * (1 / 2) := by
            refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
              ((hφ_cont.mul (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable (-1) 1)
              ((hφ_cont.mul continuous_const).intervalIntegrable (-1) 1) fun y hy => ?_
            have hgx : g (x - y) = 0 := hg_zero_of_abs (x - y) (by
              rw [abs_of_pos (by linarith [hy.2])]; linarith [hy.2])
            have hhx : h (x - y) ≤ 1 / 2 := hh_le_half (x - y)
            dsimp only [f]
            rw [hgx, zero_add]
            exact mul_le_mul_of_nonneg_left hhx (hφ_nonneg y)
        _ = 1 / 2 := by rw [intervalIntegral.integral_mul_const, hφ_int, one_mul]
  refine ⟨f, hf_cont, hf_nonneg, hf_lt, 5, 7, by norm_num, ?_, ?_⟩
  · intro x
    rw [hmol_half 5 (by norm_num)]
    exact hmol_le x
  · intro x
    rw [hmol_half 7 (by norm_num)]
    exact hmol_le x
