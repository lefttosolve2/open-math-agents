import OMAStatements.S_mse_3808070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3808070.main := by
  intro f hf
  rw [continuous_iff_continuousAt]
  intro x0
  have hb : ∀ x, |f x - f x0| ≤ (|x| + |x0|) * |x - x0| := by
    intro x
    obtain ⟨h1, h2⟩ := hf x x0
    rw [abs_le]
    constructor
    · have h3 : -(|x0| * |x - x0|) ≤ x0 * (x - x0) := by
        rw [← abs_mul]
        exact neg_abs_le _
      nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg (x - x0))]
    · have h3 : x * (x - x0) ≤ |x| * |x - x0| := by
        rw [← abs_mul]
        exact le_abs_self _
      nlinarith [mul_nonneg (abs_nonneg x0) (abs_nonneg (x - x0))]
  have hlim : Filter.Tendsto (fun x => (|x| + |x0|) * |x - x0|) (nhds x0)
      (nhds ((|x0| + |x0|) * |x0 - x0|)) :=
    ((continuous_abs.add continuous_const).mul (continuous_abs.comp (continuous_id.sub continuous_const))).tendsto x0
  rw [sub_self, abs_zero, mul_zero] at hlim
  have h0 : Filter.Tendsto (fun x => f x - f x0) (nhds x0) (nhds 0) :=
    squeeze_zero_norm (fun x => by rw [Real.norm_eq_abs]; exact hb x) hlim
  have h1 := h0.add_const (f x0)
  show Filter.Tendsto f (nhds x0) (nhds (f x0))
  simpa using h1
