import OMAStatements.S_mo_99052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    have hz : z = -(x+y) := by linear_combination h
    subst hz
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_eq_mul_self X
    obtain ⟨y0, hy⟩ := IsAlgClosed.exists_eq_mul_self Y
    have key : (x*y0 - (Z-X-Y)/2) * (x*y0 + (Z-X-Y)/2) = 0 := by
      linear_combination (-1/4 : ℂ) * h - Y * hx - x*x * hy
    rcases mul_eq_zero.mp key with h1 | h1
    · refine ⟨x, y0, -(x+y0), by ring, ?_, ?_, ?_⟩
      · linear_combination -hx
      · linear_combination -hy
      · linear_combination 2 * h1 - hx - hy
    · refine ⟨x, -y0, -(x+(-y0)), by ring, ?_, ?_, ?_⟩
      · linear_combination -hx
      · linear_combination -hy
      · linear_combination -2 * h1 - hx - hy
