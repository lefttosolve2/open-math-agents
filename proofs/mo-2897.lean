import OMAStatements.S_mo_2897
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  let r := Real.sqrt (1 / 3)
  have hr : r ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by nlinarith
  let x := Real.sqrt ((1 + r) / 2)
  let y := Real.sqrt ((1 - r) / 4)
  have hx : x ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
  have hy : y ^ 2 = (1 - r) / 4 := Real.sq_sqrt (by linarith)
  have hxy : x ^ 2 * y ^ 2 = 1 / 12 := by rw [hx, hy]; nlinarith
  refine ⟨⟨x, 0⟩, ⟨y, y⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  · nlinarith
  · calc
      (x * y + y * x) * (x * y + y * x) +
        (x * y + -(y * x)) * (x * y + -(y * x)) = 4 * (x ^ 2 * y ^ 2) := by ring
      _ = _ := by rw [hxy]; norm_num
  · have h : x * x - (y * y + y * y) = r := by nlinarith
    rw [h]
    nlinarith
  · ring_nf
    nlinarith
