import OMAStatements.S_mo_30702
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have hbc : b + c ≠ 0 := by positivity
  have hab : a + b ≠ 0 := by positivity
  have key : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2) =
      (b*(a+b+c)/((a+b)^2*(b+c)^2)) *
        ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b))) := by
    field_simp
    ring
  have hpos : 0 < b*(a+b+c)/((a+b)^2*(b+c)^2) := by positivity
  have hS : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by positivity
  have iff1 : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    rw [← sub_eq_zero, key]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hpos.ne', fun h => by rw [h, mul_zero]⟩
  refine ⟨iff1, fun h => ?_⟩
  rcases mul_eq_zero.mp (iff1.mp h) with h1 | h1
  · linarith
  · exact absurd h1 hS.ne'
