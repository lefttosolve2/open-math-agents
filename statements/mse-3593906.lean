import Mathlib

/-!
# Outer measure of A ∩ (-n, n) tends to the outer measure of A

The question asks to prove `lim_{n→∞} m*(A ∩ (-n, n)) = m*(A)` for every set `A ⊆ ℝ`, where `m*` is Lebesgue outer measure (no measurability assumed).
Formalized here with `MeasureTheory.volume` on `ℝ`, which evaluates to Lebesgue outer measure on arbitrary sets: for every `A : Set ℝ`, `volume (A ∩ Ioo (-n) n) → volume A` as `n → ∞`.

Source: https://math.stackexchange.com/questions/3593906
-/

namespace OMA.S_mse_3593906

theorem main : ∀ A : Set ℝ, Filter.Tendsto (fun n : ℕ => MeasureTheory.volume (A ∩ Set.Ioo (-(n : ℝ)) n)) Filter.atTop (nhds (MeasureTheory.volume A)) := by
  sorry

end OMA.S_mse_3593906
