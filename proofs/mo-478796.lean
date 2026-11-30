import OMAStatements.S_mo_478796
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_478796.main := by
  intro Ω _ μ _ K f _ hf hInt
  constructor
  · intro hZero y
    let a : Ω → ℝ := fun x => K x y * f x * f x
    let φ : ℝ → ℝ := fun t => t / (1 + t ^ 2)
    let r : Ω → ℝ := fun x => φ (a x)
    let h : Ω → ℝ := fun x => f x * r x
    let b : Ω → ℝ := fun x => (a x) ^ 2 / (1 + (a x) ^ 2)
    have ha : MeasureTheory.Integrable a μ := by
      simpa only [a] using hInt f hf y
    have hφ_cont : Continuous φ := by
      dsimp [φ]
      exact continuous_id.div (continuous_const.add (continuous_id.pow 2)) (by
        intro t
        have ht : (0 : ℝ) < 1 + t ^ 2 := by positivity
        exact ne_of_gt ht)
    have hr : MeasureTheory.AEStronglyMeasurable r μ := by
      dsimp [r]
      exact hφ_cont.comp_aestronglyMeasurable ha.aestronglyMeasurable
    have hh_meas : MeasureTheory.AEStronglyMeasurable h μ := by
      dsimp [h]
      exact hf.aestronglyMeasurable.mul hr
    have hh_bound : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ := by
      filter_upwards with x
      dsimp [h]
      change |f x * r x| ≤ |f x|
      have hr_abs : |r x| ≤ 1 := by
        dsimp [r, φ]
        rw [abs_div]
        have hden : 0 < 1 + (a x) ^ 2 := by positivity
        rw [abs_of_pos hden, div_le_one hden]
        have hsq : (a x) ^ 2 = |a x| ^ 2 := by rw [sq_abs]
        nlinarith [sq_nonneg (|a x| - (1 / 2 : ℝ))]
      calc
        |f x * r x| = |f x| * |r x| := abs_mul _ _
        _ ≤ |f x| * 1 := mul_le_mul_of_nonneg_left hr_abs (abs_nonneg _)
        _ = |f x| := mul_one _
    have hh : MeasureTheory.MemLp h 2 μ :=
      MeasureTheory.MemLp.of_le hf hh_meas hh_bound
    have heq : (fun x => K x y * f x * h x) =ᵐ[μ] b := by
      filter_upwards with x
      dsimp [h, r, φ, b, a]
      ring
    have hb : MeasureTheory.Integrable b μ := (hInt h hh y).congr heq
    have hb_nonneg : 0 ≤ᵐ[μ] b := by
      filter_upwards with x
      dsimp [b]
      exact div_nonneg (sq_nonneg (a x)) (by positivity)
    have hb_integral : ∫ x, b x ∂μ = 0 := by
      calc
        ∫ x, b x ∂μ = ∫ x, K x y * f x * h x ∂μ := by
          exact MeasureTheory.integral_congr_ae heq.symm
        _ = 0 := hZero h hh y
    have hb_zero : b =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hb_nonneg hb).mp hb_integral
    filter_upwards [hb_zero] with x hx
    dsimp [b] at hx
    have hden_pos : 0 < 1 + (a x) ^ 2 := by positivity
    have hden : (1 + (a x) ^ 2) ≠ 0 := ne_of_gt hden_pos
    have hsq0 : (a x) ^ 2 = 0 := by
      exact (div_eq_zero_iff.mp hx).resolve_right hden
    have ha0 : a x = 0 := sq_eq_zero_iff.mp hsq0
    dsimp [a] at ha0
    rcases mul_eq_zero.mp ha0 with hkf | hf0
    · exact hkf
    · simp [hf0]
  · intro hZero h _ y
    have heq : (fun x => K x y * f x * h x) =ᵐ[μ] 0 := by
      filter_upwards [hZero y] with x hx
      simp [hx]
    calc
      ∫ x, K x y * f x * h x ∂μ = ∫ _x, (0 : ℝ) ∂μ :=
        MeasureTheory.integral_congr_ae heq
      _ = 0 := by simp
