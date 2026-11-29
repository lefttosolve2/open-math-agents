import OMAStatements.S_mo_156515
import Mathlib

open OMA.S_mo_156515

private theorem minimumCost (a b : ℝ) (ha : 0 ≤ a) (hb : (6 / 5) * a ≤ b) :
    IsLeast (Set.range (fun t => a * edgeCost (1 - t) + b * edgeCost t)) (a * (11 / 10)) := by
  constructor
  · exact ⟨0, by norm_num [edgeCost]⟩
  · rintro _ ⟨t, rfl⟩
    have h₁ : 11 / 10 - (6 / 5) * t ≤ edgeCost (1 - t) := by
      unfold edgeCost
      nlinarith [le_abs_self (1 - t), sq_nonneg t]
    have h₂ : |t| ≤ edgeCost t := by
      unfold edgeCost
      nlinarith [sq_nonneg t]
    have hb₀ : 0 ≤ b := (mul_nonneg (by norm_num) ha).trans hb
    have h₃ := mul_le_mul_of_nonneg_left h₁ ha
    have h₄ := mul_le_mul_of_nonneg_left h₂ hb₀
    have h₅ := mul_le_mul_of_nonneg_right hb (abs_nonneg t)
    have h₆ := mul_le_mul_of_nonneg_left (le_abs_self t)
      (show 0 ≤ (6 / 5 : ℝ) * a by positivity)
    nlinarith only [h₃, h₄, h₅, h₆]

private theorem sameData (c : ℝ) (hc : 3 ≤ c) : CostData 1 1 c (11 / 10) (11 / 10) (22 / 10) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using minimumCost 1 (1 + c) (by norm_num) (by linarith)
  · simpa using minimumCost 1 (1 + c) (by norm_num) (by linarith)
  · norm_num at ⊢
    convert minimumCost 2 c (by norm_num) (by linarith) using 1 <;> norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156515.main) := by
  intro h
  have hh := h 1 1 3 1 1 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨11 / 10, 11 / 10, 22 / 10, sameData 3 (by norm_num), sameData 4 (by norm_num)⟩
  have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hh
  norm_num at this
