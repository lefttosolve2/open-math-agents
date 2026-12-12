import Mathlib

/-!
# p(z_n) → p(z_0) for polynomials when z_n → z_0

The question asks to show that if `z_k → z_0` then `p(z_k) → p(z_0)` for every polynomial `p`.
Formalized here: for a complex polynomial `p` and a complex sequence.

Source: https://math.stackexchange.com/questions/2049303
-/

namespace OMA.S_mse_2049303

theorem main : ∀ (p : Polynomial ℂ) (z : ℕ → ℂ) (z₀ : ℂ), Filter.Tendsto z Filter.atTop (nhds z₀) → Filter.Tendsto (fun n => p.eval (z n)) Filter.atTop (nhds (p.eval z₀)) := by
  sorry

end OMA.S_mse_2049303
