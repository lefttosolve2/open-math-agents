import OMAReductions.R_arxiv_2403_17783_R1
import Mathlib

open OMA.S_arxiv_2403_17783

theorem OMA.solution : OMA.R_arxiv_2403_17783_R1.H1 := by
  rintro ⟨C, h⟩
  refine ⟨Real.sqrt C, fun n hn G hG S x hS => ?_⟩
  have hR : ((S.card : ℕ) : ℝ) ^ 2 ≤ (C : ℝ) * ((Nat.card (MulAction.stabilizer G x) : ℕ) : ℝ) ^ 2 * (n : ℝ) := by
    exact_mod_cast h n hn G hG S x hS
  calc (S.card : ℝ) = Real.sqrt ((S.card : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt ((C : ℝ) * ((Nat.card (MulAction.stabilizer G x) : ℕ) : ℝ) ^ 2 * (n : ℝ)) :=
        Real.sqrt_le_sqrt hR
    _ = Real.sqrt C * (Nat.card (MulAction.stabilizer G x) : ℝ) * Real.sqrt n := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (Nat.cast_nonneg _)]
