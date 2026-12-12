import Mathlib

/-!
# U_{n+1} = (U_n + V_n)/2, V_{n+1} = √(U_{n+1}V_n) have a common limit

The question: `U₀ = 1`, `V₀ = 2`, `U_{n+1} = (U_n + V_n)/2`, `V_{n+1} = √(U_{n+1} V_n)`; prove the two sequences have a common limit. By induction `0 < U_n ≤ V_n`; `U` increases, `V` decreases, and `V_{n+1} − U_{n+1} ≤ (V_n − U_n)/2`.

Source: https://math.stackexchange.com/questions/2918287
-/

namespace OMA.S_mse_2918287

theorem main : ∀ U V : ℕ → ℝ, U 0 = 1 → V 0 = 2 → (∀ n, U (n + 1) = (U n + V n) / 2) → (∀ n, V (n + 1) = Real.sqrt (U (n + 1) * V n)) → ∃ L : ℝ, Filter.Tendsto U Filter.atTop (nhds L) ∧ Filter.Tendsto V Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_2918287
