import OMAStatements.S_mo_325910
import Mathlib.Tactic.Ring

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_325910.main := by
  intro S _ ν _ μ _ q E r B hr intE pos intq intavg mono one small e
  constructor
  · intro D hD δ h
    rw [← smul_eq_mul,← integral_indicator_const δ hD]
    apply integral_mono ((integrable_const δ).indicator hD) intE
    intro v
    by_cases hv : v ∈ D
    · simpa [hv] using h v hv
    · simpa [hv] using pos v
  · intro ok
    have threshold : (∫ v, q r v ∂ν) ≤ 1-e*r^2/12 := by
      have cmp (v) : q r v ≤ (1+B*r^3) - E v * (r^2/6) := by linarith [small v]
      have h := integral_mono (intq r)
        ((integrable_const (1+B*r^3)).sub (intE.mul_const (r^2/6))) cmp
      change (∫ v, q r v ∂ν) ≤ ∫ v, (1+B*r^3) - E v * (r^2/6) ∂ν at h
      rw [integral_sub (integrable_const _) (intE.mul_const _), integral_const,
        integral_mul_const,probReal_univ,one_smul] at h
      change (∫ v, q r v ∂ν) ≤ 1+B*r^3-e*(r^2/6) at h
      linarith [mul_le_mul_of_nonneg_right ok (sq_nonneg r)]
    let c := e*r^2/12
    have ht (t : ℝ) : (∫ v, q t v ∂ν) ≤ 1 - (Ici r).indicator (fun _ => c) t := by
      by_cases h : r ≤ t
      · rw [indicator_of_mem (mem_Ici.mpr h)]
        exact (integral_mono (intq t) (intq r) (fun v => mono v h)).trans threshold
      · rw [indicator_of_notMem (show t ∉ Ici r from h), sub_zero]
        simpa using integral_mono (intq t) (integrable_const (1:ℝ)) (one t)
    have hc := (integrable_const (μ := μ) c).indicator (measurableSet_Ici (a := r))
    calc
      _ ≤ ∫ t, (1:ℝ) - (Ici r).indicator (fun _ => c) t ∂μ :=
        integral_mono intavg ((integrable_const _).sub hc) ht
      _ = _ := by
        rw [integral_sub (integrable_const _) hc,integral_const,
          integral_indicator_const c measurableSet_Ici,smul_eq_mul,mul_one,smul_eq_mul]
