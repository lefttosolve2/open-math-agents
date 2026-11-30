import OMAStatements.S_arxiv_1909_07513
import Mathlib

open MeasureTheory

open OMA.S_arxiv_1909_07513

namespace OMA.P_arxiv_1909_07513

/-- Pointwise bounds used in the lemma. -/
lemma g_bounds (ε x : ℝ) (hε : 0 < ε) (hε6 : ε ≤ 1 / 6) (hx : 1 ≤ x) :
    0 ≤ 1 / ((ε⁻¹ * x - 1) * (ε⁻¹ * x - 2)) ∧
      1 / ((ε⁻¹ * x - 1) * (ε⁻¹ * x - 2)) ≤ 9 / 5 * ε ^ 2 := by
  have e1 : ε⁻¹ * x - 1 = (x - ε) / ε := by field_simp
  have e2 : ε⁻¹ * x - 2 = (x - 2 * ε) / ε := by field_simp
  rw [e1, e2]
  have h1 : 0 < x - ε := by linarith
  have h2 : 0 < x - 2 * ε := by linarith
  have key : 1 / ((x - ε) / ε * ((x - 2 * ε) / ε)) = ε ^ 2 / ((x - ε) * (x - 2 * ε)) := by
    field_simp
  rw [key]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : 5 / 9 ≤ (x - ε) * (x - 2 * ε) := by nlinarith
  nlinarith [sq_nonneg ε]

lemma h_lower (ε x : ℝ) (hε : 0 < ε) (hε6 : ε ≤ 1 / 6) (hx : 1 ≤ x) :
    ε * (1 / x) ≤ 1 / (ε⁻¹ * x - 2) := by
  have e2 : ε⁻¹ * x - 2 = (x - 2 * ε) / ε := by field_simp
  rw [e2]
  have h2 : 0 < x - 2 * ε := by linarith
  rw [one_div_div, mul_one_div, div_le_div_iff₀ (by linarith) h2]
  nlinarith

lemma h_upper (ε x : ℝ) (hε : 0 < ε) (hε6 : ε ≤ 1 / 6) (hx : 1 ≤ x) :
    1 / (ε⁻¹ * x - 1) ≤ ε * (1 / x) + ε / 5 := by
  have e1 : ε⁻¹ * x - 1 = (x - ε) / ε := by field_simp
  rw [e1]
  have h1 : 0 < x - ε := by linarith
  have hx0 : 0 < x := by linarith
  rw [one_div_div, div_le_iff₀ h1]
  have : ε * (1 / x) * (x - ε) = ε - ε ^ 2 / x := by field_simp
  rw [add_mul, this]
  have h3 : ε ^ 2 / x ≤ ε / 5 * (x - ε) := by
    rw [div_le_iff₀ hx0]
    have hxx : 5 / 6 ≤ (x - ε) * x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxx (le_of_lt hε)]
  linarith

end OMA.P_arxiv_1909_07513

open OMA.P_arxiv_1909_07513

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_07513.main := by
  intro Ω _ P _ X X' ε hε hε6 hX hX' h1 h1' hdiff
  -- integrability of bounded measurable functions
  have intg : ∀ (Y : Ω → ℝ), Measurable Y → (∀ᵐ ω ∂P, 1 ≤ Y ω) →
      Integrable (fun ω => 1 / ((ε⁻¹ * Y ω - 1) * (ε⁻¹ * Y ω - 2))) P := by
    intro Y hY hY1
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (9 / 5 * ε ^ 2) ?_
    filter_upwards [hY1] with ω hω
    obtain ⟨a, b⟩ := g_bounds ε (Y ω) hε hε6 hω
    rw [Real.norm_eq_abs, abs_of_nonneg a]
    exact b
  have part1 : ∀ (Y : Ω → ℝ), Measurable Y → (∀ᵐ ω ∂P, 1 ≤ Y ω) →
      (0 ≤ ∫ ω, 1 / ((ε⁻¹ * Y ω - 1) * (ε⁻¹ * Y ω - 2)) ∂P ∧
        ∫ ω, 1 / ((ε⁻¹ * Y ω - 1) * (ε⁻¹ * Y ω - 2)) ∂P ≤ 9 / 5 * ε ^ 2) := by
    intro Y hY hY1
    constructor
    · apply integral_nonneg_of_ae
      filter_upwards [hY1] with ω hω
      exact (g_bounds ε (Y ω) hε hε6 hω).1
    · have : ∫ ω, 1 / ((ε⁻¹ * Y ω - 1) * (ε⁻¹ * Y ω - 2)) ∂P ≤ ∫ _ω, 9 / 5 * ε ^ 2 ∂P := by
        apply integral_mono_ae (intg Y hY hY1) (integrable_const _)
        filter_upwards [hY1] with ω hω
        exact (g_bounds ε (Y ω) hε hε6 hω).2
      simpa using this
  refine ⟨part1 X hX h1, part1 X' hX' h1', ?_⟩
  -- the last claim
  have inv_int : ∀ (Y : Ω → ℝ), Measurable Y → (∀ᵐ ω ∂P, 1 ≤ Y ω) →
      Integrable (fun ω => 1 / Y ω) P := by
    intro Y hY hY1
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [hY1] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_one (by linarith)]
    exact hω
  have intA : Integrable (fun ω => 1 / (ε⁻¹ * X ω - 2)) P := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (3 / 2 * ε) ?_
    filter_upwards [h1] with ω hω
    have e2 : ε⁻¹ * X ω - 2 = (X ω - 2 * ε) / ε := by field_simp
    have h2 : 0 < X ω - 2 * ε := by linarith
    rw [e2, one_div_div, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_iff₀ h2]
    nlinarith
  have intB : Integrable (fun ω => 1 / (ε⁻¹ * X' ω - 1)) P := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (6 / 5 * ε) ?_
    filter_upwards [h1'] with ω hω
    have e1 : ε⁻¹ * X' ω - 1 = (X' ω - ε) / ε := by field_simp
    have h2 : 0 < X' ω - ε := by linarith
    rw [e1, one_div_div, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_iff₀ h2]
    nlinarith
  have hA : ε * ∫ ω, 1 / X ω ∂P ≤ ∫ ω, 1 / (ε⁻¹ * X ω - 2) ∂P := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((inv_int X hX h1).const_mul ε) intA
    filter_upwards [h1] with ω hω
    exact h_lower ε (X ω) hε hε6 hω
  have hB : ∫ ω, 1 / (ε⁻¹ * X' ω - 1) ∂P ≤ ε * (∫ ω, 1 / X' ω ∂P) + ε / 5 := by
    have : ∫ ω, (ε * (1 / X' ω) + ε / 5) ∂P = ε * (∫ ω, 1 / X' ω ∂P) + ε / 5 := by
      rw [integral_add ((inv_int X' hX' h1').const_mul ε) (integrable_const _),
        integral_const_mul]
      simp
    rw [← this]
    apply integral_mono_ae intB (((inv_int X' hX' h1').const_mul ε).add (integrable_const _))
    filter_upwards [h1'] with ω hω
    exact h_upper ε (X' ω) hε hε6 hω
  nlinarith
