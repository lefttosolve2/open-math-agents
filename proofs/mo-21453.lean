import OMAStatements.S_mo_21453
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_21453.main := by
  intro T hT
  have hI : ∫ t : AddCircle T, (fourier 1 t : ℂ) = 0 := by
    have h1 : ∫ t : AddCircle T, (fourier 1 (t + ((T / 2 / ((1 : ℤ) : ℝ) : ℝ) : AddCircle T)) : ℂ)
        = ∫ t : AddCircle T, (fourier 1 t : ℂ) :=
      integral_add_right_eq_self (fun t : AddCircle T => (fourier 1 t : ℂ)) _
    have h2 : ∀ t : AddCircle T,
        (fourier 1 (t + ((T / 2 / ((1 : ℤ) : ℝ) : ℝ) : AddCircle T)) : ℂ) = - fourier 1 t :=
      fun t => fourier_add_half_inv_index one_ne_zero hT.out t
    simp only [h2] at h1
    rw [integral_neg] at h1
    have h3 : (2 : ℂ) * ∫ t : AddCircle T, (fourier 1 t : ℂ) = 0 := by
      linear_combination -h1
    simpa using h3
  refine ⟨fun t => fourier 1 t, fun _ => 1, (fourier 1).continuous, continuous_const, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, memLp_const 1⟩
    refine MemLp.of_bound (fourier 1).continuous.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun x =>
      (ContinuousMap.norm_coe_le_norm (fourier 1) x).trans (fourier_norm 1).le
  · intro h
    have h1 := MeasureTheory.Measure.eq_of_ae_eq h (fourier 1).continuous continuous_const
    have h2 := congrFun h1 (0 : AddCircle T)
    simp [fourier_eval_zero] at h2
  · intro h
    have h1 := MeasureTheory.Measure.eq_of_ae_eq h continuous_const continuous_const
    have h2 := congrFun h1 (0 : AddCircle T)
    simp at h2
  · intro x
    simpa using hI
