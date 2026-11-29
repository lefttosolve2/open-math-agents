import OMAStatements.S_mo_173367

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173367.main) := by
  intro ⟨d, s, p, q, a, C, hd, hs, hp, _, hineq⟩
  have hp_pos : 0 < p := by linarith
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) (φ : EuclideanSpace ℝ (Fin d) → ℝ) := φ.contDiff
  have hφp_cont : Continuous (fun x => |φ x| ^ p) :=
    (Real.continuous_rpow_const hp_pos.le).comp (continuous_abs.comp hφ_smooth.continuous)
  have hφp_comp : HasCompactSupport (fun x => |φ x| ^ p) :=
    φ.hasCompactSupport.comp_left (g := fun y : ℝ => |y| ^ p)
      (by rw [abs_zero, Real.zero_rpow hp_pos.ne'])
  have hI_pos : 0 < ∫ x, |φ x| ^ p := by
    apply hφp_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hφp_comp
      (fun x => Real.rpow_nonneg (abs_nonneg _) p) (x := 0)
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), abs_one, Real.one_rpow]
    exact one_ne_zero
  let I : ℝ := ∫ x, |φ x| ^ p
  let M : ℝ := C * (eLpNorm (fun x => ‖iteratedFDeriv ℝ a (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖)
    q volume).toReal
  let e₀ : EuclideanSpace ℝ (Fin d) := PiLp.single 2 ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    dsimp only [e₀]; rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
  have hIp_pos : 0 < I ^ (1 / p) := Real.rpow_pos_of_pos hI_pos (1 / p)
  let B : ℝ := max 1 ((max M 0 + 1) / I ^ (1 / p))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R : ℝ := B ^ (p / s)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hB_pos (p / s)
  let v : EuclideanSpace ℝ (Fin d) := (R + 2) • e₀
  have hv_norm : ‖v‖ = R + 2 := by
    dsimp only [v]; rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ (x + (-v))
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := hφ_smooth.comp (contDiff_id.add contDiff_const)
  have hu_comp : HasCompactSupport u :=
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-v))
  have hbound := hineq u hu_smooth hu_comp
  have hrhs : eLpNorm (fun x => ‖iteratedFDeriv ℝ a u x‖) q volume =
      eLpNorm (fun x => ‖iteratedFDeriv ℝ a (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖) q volume := by
    have hder : (fun x => ‖iteratedFDeriv ℝ a u x‖) =
        (fun y => ‖iteratedFDeriv ℝ a (φ : EuclideanSpace ℝ (Fin d) → ℝ) y‖) ∘ (· + (-v)) :=
      funext fun x => congrArg norm (iteratedFDeriv_comp_add_right a (-v) x)
    rw [hder]
    exact eLpNorm_comp_measurePreserving
      ((hφ_smooth.continuous_iteratedFDeriv (mod_cast le_top)).norm.aestronglyMeasurable)
      (measurePreserving_add_right volume (-v))
  rw [hrhs] at hbound
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      R ^ s * |φ (x + (-v))| ^ p ≤ (1 + ‖x‖) ^ s * |u x| ^ p := fun x => by
    by_cases hlt : ‖x + (-v)‖ < 2
    · have hxv : R ≤ ‖x‖ := by
        have htri : ‖v‖ ≤ ‖x‖ + ‖x + (-v)‖ := by
          have h1 : v = x - (x + (-v)) := by abel
          calc ‖v‖ = ‖x - (x + (-v))‖ := congrArg norm h1
            _ ≤ ‖x‖ + ‖x + (-v)‖ := norm_sub_le _ _
        linarith
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hR_pos.le (by linarith) hs.le) (Real.rpow_nonneg (abs_nonneg _) p)
    · have hzero : φ (x + (-v)) = 0 := φ.zero_of_le_dist (by
        rw [dist_zero_right]; exact not_lt.mp hlt)
      change R ^ s * |φ (x + (-v))| ^ p ≤ (1 + ‖x‖) ^ s * |φ (x + (-v))| ^ p
      rw [hzero, abs_zero, Real.zero_rpow hp_pos.ne', mul_zero, mul_zero]
  have hup_comp : HasCompactSupport (fun x => |φ (x + (-v))| ^ p) :=
    hφp_comp.comp_homeomorph (Homeomorph.addRight (-v))
  have hup_cont : Continuous (fun x => |φ (x + (-v))| ^ p) :=
    hφp_cont.comp (continuous_id.add continuous_const)
  have hint_le : R ^ s * I ≤ ∫ x, (1 + ‖x‖) ^ s * |u x| ^ p := by
    calc R ^ s * I = ∫ x, R ^ s * |φ (x + (-v))| ^ p := by
          rw [integral_const_mul, integral_add_right_eq_self (fun x => |φ x| ^ p) (-v)]
      _ ≤ ∫ x, (1 + ‖x‖) ^ s * |u x| ^ p :=
          integral_mono ((continuous_const.mul hup_cont).integrable_of_hasCompactSupport
            hup_comp.mul_left)
            ((((Real.continuous_rpow_const hs.le).comp
              (continuous_const.add continuous_norm)).mul hup_cont).integrable_of_hasCompactSupport
              hup_comp.mul_left) hpt
  have hpow : B * I ^ (1 / p) ≤ M := by
    have h1 : (R ^ s * I) ^ (1 / p) ≤ M :=
      (Real.rpow_le_rpow (by positivity) hint_le (by positivity)).trans hbound
    have h2 : (R ^ s * I) ^ (1 / p) = B * I ^ (1 / p) := by
      rw [Real.mul_rpow (by positivity) hI_pos.le, ← Real.rpow_mul hR_pos.le]
      dsimp only [R]
      rw [← Real.rpow_mul hB_pos.le,
        show (p / s) * (s * (1 / p)) = 1 by
          rw [← mul_assoc, div_mul_cancel₀ p hs.ne', mul_one_div_cancel hp_pos.ne'],
        Real.rpow_one]
    rwa [h2] at h1
  have hBM : max M 0 + 1 ≤ B * I ^ (1 / p) := by
    have hle : (max M 0 + 1) / I ^ (1 / p) ≤ B := le_max_right _ _
    have hm := mul_le_mul_of_nonneg_right hle hIp_pos.le
    rwa [div_mul_cancel₀ _ hIp_pos.ne'] at hm
  linarith [le_max_left M 0]
