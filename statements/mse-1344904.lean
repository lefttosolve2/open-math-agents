import Mathlib

/-!
# The kernel of the dual map is the annihilator of the range

The question asks to show `ker T̂ = ann(range T)`.
Formalized here: for a linear map `T : V →ₗ[K] W` over a field, `ker T.dualMap` is the dual annihilator of `range T`.

Source: https://math.stackexchange.com/questions/1344904
-/

namespace OMA.S_mse_1344904

theorem main : ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (T : V →ₗ[K] W), LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator := by
  sorry

end OMA.S_mse_1344904
