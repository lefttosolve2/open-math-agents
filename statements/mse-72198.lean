import Mathlib

/-!
# l^p(N) is a Banach space

The question asks for a proof that `l^p(ℕ)` is a Banach space.
Formalized here: completeness of `lp (fun _ : ℕ => ℝ) p` for `1 ≤ p`.

Source: https://math.stackexchange.com/questions/72198
-/

namespace OMA.S_mse_72198

theorem main : ∀ (p : ENNReal) [Fact (1 ≤ p)], CompleteSpace (lp (fun _ : ℕ => ℝ) p) := by
  sorry

end OMA.S_mse_72198
