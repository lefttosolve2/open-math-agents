import OMAStatements.S_mse_3384485
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3384485.main := by
  intro n a ha hs
  have main : ∀ m : ℕ, ∑ i ∈ Finset.range m, a i ≤ 1 → ∏ i ∈ Finset.range m, (1 + a i) ≤ 1 + ∑ i ∈ Finset.range m, a i + (∑ i ∈ Finset.range m, a i) ^ 2 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ] at hm
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hS : 0 ≤ ∑ i ∈ Finset.range m, a i := Finset.sum_nonneg (fun i _ => ha i)
      have hai := ha m
      have h1S : ∑ i ∈ Finset.range m, a i ≤ 1 := by linarith
      have ih' := ih h1S
      calc (∏ i ∈ Finset.range m, (1 + a i)) * (1 + a m) ≤ (1 + ∑ i ∈ Finset.range m, a i + (∑ i ∈ Finset.range m, a i) ^ 2) * (1 + a m) :=
            mul_le_mul_of_nonneg_right ih' (by linarith)
        _ ≤ 1 + (∑ i ∈ Finset.range m, a i + a m) + (∑ i ∈ Finset.range m, a i + a m) ^ 2 := by
            nlinarith [mul_nonneg hai (mul_nonneg hS (sub_nonneg.2 h1S)), sq_nonneg (a m)]
  have h := main n hs
  have hS : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg (fun i _ => ha i)
  nlinarith [mul_nonneg hS (sub_nonneg.2 hs)]
