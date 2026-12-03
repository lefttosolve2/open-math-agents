import Mathlib

/-!
# The range of the transpose map is the annihilator of the kernel

The question asks to show `Im Tᵗ = (ker T)°`.
Formalized here: for a linear map `T : V →ₗ[K] W` over a field, the range of `T.dualMap` is the dual annihilator of `ker T`.

Source: https://math.stackexchange.com/questions/1169835
-/

namespace OMA.S_mse_1169835

theorem main : ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (T : V →ₗ[K] W), LinearMap.range T.dualMap = (LinearMap.ker T).dualAnnihilator := by
  sorry

end OMA.S_mse_1169835
