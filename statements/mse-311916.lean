import Mathlib

/-!
# A nonzero vector has nonzero image under some linear functional

The question asks whether a non-zero vector can have zero image under every linear functional.
Formalized here: for a vector space `V` over a field `K` and `v ≠ 0`, there is a linear functional `f` with `f v ≠ 0`.

Source: https://math.stackexchange.com/questions/311916
-/

namespace OMA.S_mse_311916

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (v : V), v ≠ 0 → ∃ f : V →ₗ[K] K, f v ≠ 0 := by
  sorry

end OMA.S_mse_311916
