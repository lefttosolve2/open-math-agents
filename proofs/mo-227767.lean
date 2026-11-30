import OMAStatements.S_mo_227767

open MeasureTheory Set
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c, hc, h⟩
  let x : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let r : ℝ := (1 / c + 1) / 4
  have hc₀ : 0 < c := by linarith
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hi : 1 / c < 1 := (div_lt_iff₀ hc₀).2 (by simpa using hc)
  have hr : r < 1 / 2 := by dsimp [r]; linarith
  have hl : 0 ≤ 1 / 2 - r := by linarith
  have hu : 1 / 2 + r ≤ 1 := by linarith
  let a : I := ⟨1 / 2 - r, hl, by linarith⟩
  let b : I := ⟨1 / 2 + r, by linarith, hu⟩
  have hball : Metric.ball x r = Ioo a b := by
    ext y
    change |(y : ℝ) - 1 / 2| < r ↔ 1 / 2 - r < (y : ℝ) ∧ (y : ℝ) < 1 / 2 + r
    rw [abs_lt]
    constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
  have hvol : (volume (Metric.ball x r)).toReal = 2 * r := by
    rw [hball, unitInterval.volume_Ioo, ENNReal.toReal_ofReal]
    · change (1 / 2 + r) - (1 / 2 - r) = _
      ring
    · change 0 ≤ (1 / 2 + r) - (1 / 2 - r)
      linarith
  have htotal : (volume (Metric.ball x (2 * r))).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      simpa using (measure_mono (subset_univ (Metric.ball x (2 * r))) :
        volume (Metric.ball x (2 * r)) ≤ volume univ))
  have hd : Metric.diam (Icc (0 : ℝ) 1) = 1 := by rw [Real.diam_Icc zero_le_one, sub_zero]
  have hle := (h x r hr₀ (by simpa [hd] using hr)).trans htotal
  rw [hvol] at hle
  have hh : c * (1 / c) = 1 := by field_simp
  dsimp [r] at hle
  nlinarith
