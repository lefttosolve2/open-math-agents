import OMAStatements.S_mo_386490
import Mathlib

/-!
Take the Dirac masses at `1 / 2` and at `0` and the function `f x = min |x| 1`. This function
is `1`-Lipschitz with values in `[0, 1]`, so `|f x - f y|` is at most `min (dist x y) 1`, which
is at most `dist x y ^ (1 / p)`. The Dirac mass at the point `(1 / 2, 0)` is a coupling of cost
`(1 / 2) ^ p`, which is smaller than `1 / 2 = f (1 / 2) - f 0` because `p > 1`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_386490.main := by
  intro p hp
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hf01 : ∀ x : ℝ, 0 ≤ min |x| 1 ∧ min |x| 1 ≤ 1 := fun x =>
    ⟨le_min (abs_nonneg x) zero_le_one, min_le_right _ _⟩
  have hcont : Continuous fun x : ℝ => min |x| 1 := continuous_abs.min continuous_const
  have hint : ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      Integrable (fun x : ℝ => min |x| 1) μ := by
    intro μ _
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 x).1]
    exact (hf01 x).2
  refine ⟨Measure.dirac (1 / 2), Measure.dirac 0, fun x => min |x| 1, inferInstance,
    inferInstance, ?_, hint _ inferInstance, hint _ inferInstance, ?_⟩
  · intro x y
    have h1 : |min |x| 1 - min |y| 1| ≤ |x - y| := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero]
      exact max_le (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg _)
    have h2 : |min |x| 1 - min |y| 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hf01 x).1, (hf01 x).2, (hf01 y).1, (hf01 y).2]
    have hinv : 1 / p ≤ 1 := by
      rw [div_le_one hp0]
      exact hp.le
    have hinv0 : 0 ≤ 1 / p := by positivity
    rw [Real.dist_eq]
    rcases le_or_gt |x - y| 1 with hd | hd
    · refine h1.trans ?_
      have hpow := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) hd hinv0 hinv
      rwa [Real.rpow_one] at hpow
    · exact h2.trans (Real.one_le_rpow hd.le hinv0)
  · have h1 : (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))).map Prod.fst =
        Measure.dirac (1 / 2 : ℝ) := Measure.map_dirac' measurable_fst _
    have h2 : (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))).map Prod.snd =
        Measure.dirac (0 : ℝ) := Measure.map_dirac' measurable_snd _
    have hle : OMA.S_mo_386490.WpPow p (Measure.dirac (1 / 2)) (Measure.dirac 0) ≤
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p)
          ∂(Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))) :=
      iInf₂_le (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))) ⟨h1, h2⟩
    have hL : ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p)
        ∂(Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))) = ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := by
      rw [lintegral_dirac]
      show ENNReal.ofReal (dist (1 / 2 : ℝ) 0 ^ p) = _
      rw [Real.dist_eq, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hR : (∫ x, min |x| 1 ∂(Measure.dirac (1 / 2 : ℝ))) -
        (∫ x, min |x| 1 ∂(Measure.dirac (0 : ℝ))) = 1 / 2 := by
      rw [integral_dirac, integral_dirac, abs_zero,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1),
        min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), sub_zero]
    have hlt : ENNReal.ofReal ((1 / 2 : ℝ) ^ p) < ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)]
      have hpow := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hp
      rwa [Real.rpow_one] at hpow
    calc OMA.S_mo_386490.WpPow p (Measure.dirac (1 / 2)) (Measure.dirac 0)
        ≤ ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p)
          ∂(Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))) := hle
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := hL
      _ < ENNReal.ofReal (1 / 2) := hlt
      _ = ENNReal.ofReal ((∫ x, min |x| 1 ∂(Measure.dirac (1 / 2 : ℝ))) -
          (∫ x, min |x| 1 ∂(Measure.dirac (0 : ℝ)))) := by rw [hR]
