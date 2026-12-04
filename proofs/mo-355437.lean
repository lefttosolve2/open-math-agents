import OMAStatements.S_mo_355437

namespace OMA.P_mo_355437
open OMA.S_mo_355437 MeasureTheory

theorem solution : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (m h n : ℝ) (hh : 0 < h) (hn : h < n),
    h * Real.log (h/n) < 0 ∧ 0 ≤ ∫ ω, (X ω-m)^2 ∂μ := by
  intro Ω _ μ X m h n hh hn
  constructor
  · have hlt : h / n < 1 := (div_lt_one (by linarith)).mpr hn
    have hpos : 0 < h / n := div_pos hh (by linarith)
    exact mul_neg_of_pos_of_neg hh (Real.log_neg hpos hlt)
  · exact MeasureTheory.integral_nonneg (fun ω => sq_nonneg _)

end OMA.P_mo_355437

theorem OMA.solution : type_of% @OMA.S_mo_355437.main := OMA.P_mo_355437.solution
