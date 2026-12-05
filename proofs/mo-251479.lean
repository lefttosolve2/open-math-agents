import OMAStatements.S_mo_251479
import Mathlib

/-!
Apply the mean value inequality on a convex set twice. On `U` the estimator is `C`-Lipschitz, so
`‖T (x + δ) - T x‖ ≤ C * ‖δ‖`. Both values lie in `V`, where the density map is `K`-Lipschitz,
so `‖p (T (x + δ)) - p (T x)‖ ≤ K * ‖T (x + δ) - T x‖ ≤ K * C * ‖δ‖`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_251479.main := by
  intro n E _ _ T p U V C K hU hV _ hK hmaps _ hTd hTb hpd hpb x δ hx hxδ
  have h1 := hU.norm_image_sub_le_of_norm_fderiv_le hTd hTb hx hxδ
  have h2 := hV.norm_image_sub_le_of_norm_fderiv_le hpd hpb (hmaps hx) (hmaps hxδ)
  rw [add_sub_cancel_left] at h1
  calc ‖p (T (x + δ)) - p (T x)‖ ≤ K * ‖T (x + δ) - T x‖ := h2
    _ ≤ K * (C * ‖δ‖) := mul_le_mul_of_nonneg_left h1 hK
    _ = K * C * ‖δ‖ := (mul_assoc K C ‖δ‖).symm
