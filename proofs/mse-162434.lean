import OMAStatements.S_mse_162434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_162434.main := by
  intro hs
  have hterm : ∀ n : ℕ, 1 / (Real.sqrt ((n : ℝ) + 1) + Real.sqrt ((n : ℝ) + 2)) = Real.sqrt ((n : ℝ) + 2) - Real.sqrt ((n : ℝ) + 1) := by
    intro n
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)
    have hp : 0 < Real.sqrt ((n : ℝ) + 1) + Real.sqrt ((n : ℝ) + 2) := by positivity
    rw [div_eq_iff hp.ne']
    linear_combination h1 - h2
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt ((i : ℝ) + 2)) = Real.sqrt ((N : ℝ) + 1) - 1 := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hterm, show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
      ring
  have ht : Filter.Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) + 1) - 1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr (fun b => ⟨⌈(b + 1) ^ 2⌉₊, fun N hN => ?_⟩)
    have h0 : ((⌈(b + 1) ^ 2⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : (b + 1) ^ 2 ≤ (N : ℝ) + 1 := by
      have := Nat.le_ceil ((b + 1) ^ 2)
      linarith
    have h2 : |b + 1| ≤ Real.sqrt ((N : ℝ) + 1) := Real.abs_le_sqrt h1
    linarith [le_abs_self (b + 1)]
  exact not_tendsto_nhds_of_tendsto_atTop ht _ (hs.hasSum.tendsto_sum_nat.congr hsum)
