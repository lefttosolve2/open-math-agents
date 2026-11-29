import OMAStatements.S_mo_82721
import Mathlib

open OMA.S_mo_82721

theorem OMA.solution : type_of% @OMA.S_mo_82721.main := by
  refine ⟨⟨1, 1, 1, -1, rfl⟩, ?_⟩
  intro a b c d h
  have hm : ∀ x : ℤ, x ∈ ({a, b, c, d} : Multiset ℤ) → x = 1 ∨ x = -1 := by
    intro x hx
    rw [h] at hx
    simpa using hx
  have ha := hm a (by simp)
  have hb := hm b (by simp)
  have hc := hm c (by simp)
  have hd := hm d (by simp)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> first
      | (exfalso; revert h; decide)
      | (simp [Matrix.det_fin_two])
