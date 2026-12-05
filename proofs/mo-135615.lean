import OMAStatements.S_mo_135615
import Mathlib
open MeasureTheory OMA.S_mo_135615
private theorem mshift (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : Integrable (fun x : ℝ => x) μ) (a : ℝ) : mean (shift a μ) = mean μ + a := by
  unfold mean shift
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp [integral_add h (integrable_const a)]
private theorem twiceS (μ : Measure ℝ) (a : ℝ) : shift (-a) (shift a μ) = μ := by
  unfold shift
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using (Measure.map_id (μ := μ))
theorem OMA.solution : type_of% @OMA.S_mo_135615.main := by
  constructor
  · intro μ ⟨hp, h⟩
    letI := hp
    have hi := h.integrable (by norm_num)
    have M := mshift μ hi
    refine ⟨⟨Measure.isProbabilityMeasure_map (by fun_prop), ?_⟩, ?_, ?_, ?_⟩
    · unfold feedback shift
      rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
      exact h.add (memLp_const _)
    · intro a
      rw [M]; constructor <;> intro ha <;> linarith
    · unfold feedback
      rw [M, show -(mean μ + mean μ) / 2 = -mean μ by ring]
      exact twiceS μ _
    · unfold feedback
      rw [M, show mean μ + -mean μ / 2 = -(-mean μ / 2) by ring]
      exact twiceS μ _
  · intro Ω _ P _ X V hX hV hx hv
    have eqn (t : ℝ) : mean (P.map (fun ω => X ω + t * V ω)) = (∫ ω, X ω ∂P) + t * ∫ ω, V ω ∂P := by
      unfold mean
      rw [integral_map (by fun_prop) (by fun_prop)]
      rw [integral_add (hx.integrable (by norm_num)) ((hv.integrable (by norm_num)).const_mul t), integral_const_mul]
    simp_rw [eqn]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ ω, V ω ∂P)).const_add (∫ ω, X ω ∂P)
