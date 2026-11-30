import OMAStatements.S_arxiv_2611_32751
import Mathlib

open OMA.S_arxiv_2611_32751 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32751.main := by
  have geo : ∀ (p : ℝ) (t : ℕ) (g : ℕ → ℝ),
      ∑ j ∈ Finset.range (t+1), (1 - p) ^ (t + 1 - 1 - j) * g j =
        (1 - p) * ∑ j ∈ Finset.range t, (1 - p) ^ (t - 1 - j) * g j + g t := by
    intro p t g
    rw [Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hj := Finset.mem_range.mp hj
      have : t + 1 - 1 - j = (t - 1 - j) + 1 := by omega
      rw [this, pow_succ]; ring
    · simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p S h hS t
    induction t with
    | zero => simp
    | succ k ih =>
      rw [hS k, ih, geo p k h, pow_succ]; ring
  · intro p t
    induction t with
    | zero => simp
    | succ k ih =>
      have := geo p k (fun _ => 1)
      simp only [mul_one] at this
      rw [this, pow_succ]
      linear_combination (1 - p) * ih
  · intro a s b x w
    simp only [direction, compGrad]; ring
  · intro b σ hσ
    rcases hσ with rfl | rfl <;>
      simp only [step, direction, compGrad, Prod.mk.injEq] <;> norm_num <;> ring
