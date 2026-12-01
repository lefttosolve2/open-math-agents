import OMAReductions.R_oeis_a183712_R1
import Mathlib

-- READY step oeis-a183712.R1.H1 | PR 98662 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1a1837

theorem gen (f : ℝ → ℝ) (hf : Continuous f) (a b B : ℝ) (hab : a ≤ b)
    (ha : f a ≤ 0) (hb : 0 ≤ f b) (hB : ∀ x, B < x → f x ≠ 0) :
    ∃ k : ℝ, IsGreatest {x : ℝ | f x = 0} k := by
  have hne : ({x : ℝ | f x = 0} : Set ℝ).Nonempty := by
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha, hb⟩
    exact ⟨c, hc0⟩
  have hbdd : BddAbove {x : ℝ | f x = 0} := by
    refine ⟨B, fun x hx => ?_⟩
    by_contra h
    exact hB x (not_le.mp h) hx
  have hcl : IsClosed {x : ℝ | f x = 0} := isClosed_eq hf continuous_const
  exact ⟨sSup {x : ℝ | f x = 0}, hcl.csSup_mem hne hbdd, fun x hx => le_csSup hbdd hx⟩

theorem h1 : ∃ k : ℝ, IsGreatest {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0} k := by
  apply gen (fun x => x ^ 3 - 3 * x ^ 2 - x + 1) (by continuity) (-1) 0 4 (by norm_num)
    (by norm_num) (by norm_num)
  intro x hx
  have : 0 < x ^ 3 - 3 * x ^ 2 - x + 1 := by nlinarith [sq_nonneg x, sq_nonneg (x - 4)]
  exact ne_of_gt this

theorem h2 : ∃ c : ℝ, IsGreatest {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0} c := by
  apply gen (fun x => 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1) (by continuity) 1 2 2 (by norm_num)
    (by norm_num) (by norm_num)
  intro x hx
  have : 0 < 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 := by nlinarith [sq_nonneg x, sq_nonneg (x - 2)]
  exact ne_of_gt this

end LB1a1837
theorem OMA.solution : OMA.R_oeis_a183712_R1.H1 := LB1a1837.h1
