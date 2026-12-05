import OMAStatements.S_mo_251479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251479.main := by
  intro n E _ _ T p U V C K hU hV hC hK hTV hprob hT hTC hp hpK x δ hx hy
  have h₁ : ‖T (x + δ) - T x‖ ≤ C * ‖(x + δ) - x‖ :=
    hU.norm_image_sub_le_of_norm_fderiv_le hT hTC hx hy
  have h₂ : ‖p (T (x + δ)) - p (T x)‖ ≤ K * ‖T (x + δ) - T x‖ :=
    hV.norm_image_sub_le_of_norm_fderiv_le hp hpK (hTV hx) (hTV hy)
  calc
    ‖p (T (x + δ)) - p (T x)‖ ≤ K * ‖T (x + δ) - T x‖ := h₂
    _ ≤ K * (C * ‖(x + δ) - x‖) := mul_le_mul_of_nonneg_left h₁ hK
    _ = K * C * ‖δ‖ := by rw [add_sub_cancel_left, mul_assoc]
