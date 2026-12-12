import OMAStatements.S_mo_331760
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨fun x => 2 * x, fun x => if 1/2 < x then 2 * x else 2 * x - 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨by linarith [hx.1], by ring⟩
  · intro x hx
    have h : (1/2:ℝ) < x := hx.1
    simp only [if_pos h]
    refine ⟨by linarith [hx.1], by ring, by nlinarith [hx.1, hx.2], by simp⟩
  · intro x hx
    have h : ¬ ((1/2:ℝ) < x) := by linarith [hx.2]
    simp only [if_neg h]
    refine ⟨by linarith [hx.1], by ring, by nlinarith [hx.1, hx.2], by intro h; linarith⟩
  · exact Set.Ioo_infinite (by norm_num)
  · intro a ha b hb h
    simp only at h
    nlinarith [ha.1, hb.1]
