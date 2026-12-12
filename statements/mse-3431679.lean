import Mathlib

/-!
# A series with shifted index still converges

The question asks for a proof that if `∑ a_k` converges then `∑ a_{k+s}` converges.
Formalized here: for a real sequence `a` and a shift `s`, summability of `a` gives summability of `k ↦ a (k + s)`.

Source: https://math.stackexchange.com/questions/3431679
-/

namespace OMA.S_mse_3431679

theorem main : ∀ (a : ℕ → ℝ) (s : ℕ), Summable a → Summable (fun k => a (k + s)) := by
  sorry

end OMA.S_mse_3431679
