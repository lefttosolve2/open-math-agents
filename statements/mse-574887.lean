import Mathlib

/-!
# If |z| = 1 and zⁿ converges, then z = 1

The question: let `z ∈ ℂ` with `|z| = 1`, and assume the sequence `a_n = zⁿ` is convergent. Prove `z = 1`. If `zⁿ → L`, then also `z^(n+1) → L` and `z^(n+1) = z · zⁿ → zL`, so `L = zL`; and `|L| = 1` since every `|zⁿ| = 1`, so `L ≠ 0` and `z = 1`.

Source: https://math.stackexchange.com/questions/574887
-/

namespace OMA.S_mse_574887

theorem main : ∀ z : ℂ, ‖z‖ = 1 → (∃ L : ℂ, Filter.Tendsto (fun n : ℕ => z ^ n) Filter.atTop (nhds L)) → z = 1 := by
  sorry

end OMA.S_mse_574887
