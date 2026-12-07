import OMAStatements.S_mse_3552744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3552744.main := by
  intro f hd h0 h1 hd1
  have hD : HasDerivAt f (deriv f 1) 1 := (hd 1 (by norm_num)).hasDerivAt
  have hs := hasDerivAt_iff_tendsto_slope.mp hD
  have ev1 : ∀ᶠ y in nhdsWithin (1 : ℝ) (Set.Iio 1), 1 < slope f 1 y :=
    (hs.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))).eventually (lt_mem_nhds hd1)
  have ev2 : ∀ᶠ y in nhdsWithin (1 : ℝ) (Set.Iio 1), y ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨y, hy1, hy2⟩ := (ev1.and ev2).exists
  have hylt : y - 1 < 0 := by linarith [hy2.2]
  rw [slope_def_field, h1] at hy1
  have hfy : f y < y := by
    rw [lt_div_iff_of_neg hylt] at hy1
    linarith
  have hcont : ContinuousOn (fun x => f x - x) (Set.Icc 0 y) := by
    intro x hx
    have hx' : x ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2, hy2.2]⟩
    exact ((hd x hx').continuousAt.sub continuousAt_id).continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun x => f x - x) y) ((fun x => f x - x) 0) := by
    constructor
    · show f y - y < 0
      linarith
    · show 0 < f 0 - 0
      linarith
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Ioo' hy2.1.le hcont hmem
  refine ⟨c, ⟨hc.1, by linarith [hc.2, hy2.2]⟩, ?_⟩
  simp only at hfc
  linarith
