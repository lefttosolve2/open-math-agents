import OMAStatements.S_arxiv_1909_07513
import Mathlib

-- Problem: bounds on rescaled reciprocal moments (arXiv 1909.07513)
-- With u = X/ε ≥ 6: (u-1)(u-2) ≥ 5u²/9 gives 0 ≤ 1/((u-1)(u-2)) ≤ 9ε²/5;
-- 1/(u-2) ≥ ε/X and 1/(u-1) ≤ ε/X + 6ε²/5, so the difference is at least
-- ε (E[1/X] - E[1/X']) - 6ε²/5 ≥ ε/2 - ε/5 = 3ε/10. All integrands are bounded, hence integrable.

open MeasureTheory

open OMA.S_arxiv_1909_07513 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_07513.main := by
  intro Ω _ P _ X X' ε hε hε6 hX hX' h1 h1' hdiff
  have hεi : 6 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]; linarith
  -- pointwise facts for x ≥ 1, with u = ε⁻¹ x
  have hu : ∀ x : ℝ, 1 ≤ x → 6 ≤ ε⁻¹ * x ∧ ε * (ε⁻¹ * x) = x := by
    intro x hx
    refine ⟨by nlinarith, by field_simp⟩
  have pw1 : ∀ x : ℝ, 1 ≤ x → 0 ≤ 1 / ((ε⁻¹ * x - 1) * (ε⁻¹ * x - 2)) ∧
      1 / ((ε⁻¹ * x - 1) * (ε⁻¹ * x - 2)) ≤ 9 / 5 * ε ^ 2 := by
    intro x hx
    obtain ⟨h6, hux⟩ := hu x hx
    set u := ε⁻¹ * x
    have hpos : 0 < (u - 1) * (u - 2) := by nlinarith
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hpos]
    have hq : 5 * u ^ 2 / 9 ≤ (u - 1) * (u - 2) := by nlinarith
    have hue : 1 ≤ (ε * u) ^ 2 := by rw [hux]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg ε)]
  have pwA : ∀ x : ℝ, 1 ≤ x → ε * (1 / x) ≤ 1 / (ε⁻¹ * x - 2) ∧
      |1 / (ε⁻¹ * x - 2)| ≤ 1 := by
    intro x hx
    obtain ⟨h6, hux⟩ := hu x hx
    set u := ε⁻¹ * x
    have hpos : 0 < u - 2 := by linarith
    refine ⟨?_, ?_⟩
    · rw [← hux, mul_one_div, div_le_div_iff₀ (by positivity) hpos]
      nlinarith
    · rw [abs_of_pos (by positivity), div_le_one hpos]; linarith
  have pwB : ∀ x : ℝ, 1 ≤ x → 1 / (ε⁻¹ * x - 1) ≤ ε * (1 / x) + 6 / 5 * ε ^ 2 ∧
      |1 / (ε⁻¹ * x - 1)| ≤ 1 := by
    intro x hx
    obtain ⟨h6, hux⟩ := hu x hx
    set u := ε⁻¹ * x
    have hpos : 0 < u - 1 := by linarith
    refine ⟨?_, ?_⟩
    · rw [← hux]
      have hu0 : 0 < u := by linarith
      have hue : 1 ≤ ε * u := by rw [hux]; exact hx
      rw [div_le_iff₀ hpos]
      have e : (ε * (1 / (ε * u)) + 6 / 5 * ε ^ 2) * (u - 1) =
          1 - 1 / u + 6 / 5 * ε ^ 2 * (u - 1) := by
        field_simp
      rw [e]
      have h1u : 1 / u ≤ 6 / 5 * ε ^ 2 * (u - 1) := by
        rw [div_le_iff₀ hu0]
        nlinarith [mul_le_mul_of_nonneg_left hue (show (0 : ℝ) ≤ ε * u by positivity)]
      linarith
    · rw [abs_of_pos (by positivity), div_le_one hpos]; linarith
  have pw0 : ∀ x : ℝ, 1 ≤ x → |1 / x| ≤ 1 := by
    intro x hx
    rw [abs_of_pos (by positivity), div_le_one (by linarith)]; exact hx
  -- integrability
  have intg : ∀ (Y : Ω → ℝ) (g : ℝ → ℝ), Measurable Y → Measurable g →
      (∀ᵐ ω ∂P, 1 ≤ Y ω) → (∀ x : ℝ, 1 ≤ x → |g x| ≤ 1) → Integrable (fun ω => g (Y ω)) P := by
    intro Y g hY hg hY1 hb
    refine (integrable_const (1 : ℝ)).mono' (hg.comp hY).aestronglyMeasurable ?_
    filter_upwards [hY1] with ω hω
    rw [Real.norm_eq_abs]; exact hb _ hω
  have intg1 : ∀ Y : Ω → ℝ, Measurable Y → (∀ᵐ ω ∂P, 1 ≤ Y ω) →
      Integrable (fun ω => 1 / ((ε⁻¹ * Y ω - 1) * (ε⁻¹ * Y ω - 2))) P := by
    intro Y hY hY1
    refine intg Y (fun x => 1 / ((ε⁻¹ * x - 1) * (ε⁻¹ * x - 2))) hY (by fun_prop) hY1 ?_
    intro x hx
    obtain ⟨a, b⟩ := pw1 x hx
    rw [abs_of_nonneg a]
    have : 9 / 5 * ε ^ 2 ≤ 1 := by nlinarith
    linarith
  have part1 : ∀ Y : Ω → ℝ, Measurable Y → (∀ᵐ ω ∂P, 1 ≤ Y ω) →
      0 ≤ ∫ ω, 1 / ((ε⁻¹ * Y ω - 1) * (ε⁻¹ * Y ω - 2)) ∂P ∧
        ∫ ω, 1 / ((ε⁻¹ * Y ω - 1) * (ε⁻¹ * Y ω - 2)) ∂P ≤ 9 / 5 * ε ^ 2 := by
    intro Y hY hY1
    constructor
    · refine integral_nonneg_of_ae ?_
      filter_upwards [hY1] with ω hω
      exact (pw1 _ hω).1
    · calc ∫ ω, 1 / ((ε⁻¹ * Y ω - 1) * (ε⁻¹ * Y ω - 2)) ∂P ≤ ∫ _ω, 9 / 5 * ε ^ 2 ∂P := by
            refine integral_mono_ae (intg1 Y hY hY1) (integrable_const _) ?_
            filter_upwards [hY1] with ω hω
            exact (pw1 _ hω).2
        _ = 9 / 5 * ε ^ 2 := by simp
  refine ⟨part1 X hX h1, part1 X' hX' h1', ?_⟩
  have iA := intg X (fun x => 1 / (ε⁻¹ * x - 2)) hX (by fun_prop) h1 (fun x hx => (pwA x hx).2)
  have iB := intg X' (fun x => 1 / (ε⁻¹ * x - 1)) hX' (by fun_prop) h1' (fun x hx => (pwB x hx).2)
  have iX := intg X (fun x => 1 / x) hX (by fun_prop) h1 pw0
  have iX' := intg X' (fun x => 1 / x) hX' (by fun_prop) h1' pw0
  have hA : ε * ∫ ω, 1 / X ω ∂P ≤ ∫ ω, 1 / (ε⁻¹ * X ω - 2) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae (iX.const_mul ε) iA ?_
    filter_upwards [h1] with ω hω
    exact (pwA _ hω).1
  have hB : ∫ ω, 1 / (ε⁻¹ * X' ω - 1) ∂P ≤ ε * ∫ ω, 1 / X' ω ∂P + 6 / 5 * ε ^ 2 := by
    have : ∫ ω, (ε * (1 / X' ω) + 6 / 5 * ε ^ 2) ∂P = ε * ∫ ω, 1 / X' ω ∂P + 6 / 5 * ε ^ 2 := by
      rw [integral_add (iX'.const_mul ε) (integrable_const _), integral_const_mul]
      simp
    rw [← this]
    refine integral_mono_ae iB ((iX'.const_mul ε).add (integrable_const _)) ?_
    filter_upwards [h1'] with ω hω
    exact (pwB _ hω).1
  have hd : ε * (1 / 2) ≤ ε * ((∫ ω, 1 / X ω ∂P) - ∫ ω, 1 / X' ω ∂P) :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  nlinarith
