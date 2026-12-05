import OMAStatements.S_mo_457329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_457329.op
    ring
  · intro hx hy
    have h : OMA.S_mo_457329.op t x y - OMA.S_mo_457329.op u x y = (t - u) * (x * y) := by
      unfold OMA.S_mo_457329.op
      ring
    rw [h, abs_mul, abs_mul]
    have h1 : |x| * |y| ≤ 1 := by
      have := mul_le_mul hx hy (abs_nonneg y) zero_le_one
      simpa using this
    calc |t - u| * (|x| * |y|) ≤ |t - u| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |t - u| := mul_one _
