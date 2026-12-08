import OMAStatements.S_mse_2311433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2311433.main := by
  intro hs
  have hp : ∀ N : ℕ, ∑ i ∈ Finset.range N, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i) = Real.sqrt N := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have ht := hs.hasSum.tendsto_sum_nat
  simp only [hp] at ht
  exact not_tendsto_nhds_of_tendsto_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) _ ht
