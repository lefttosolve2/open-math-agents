import OMAStatements.S_mo_2897

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  let x := Real.sqrt ((3+s)/6)
  let y := Real.sqrt ((3-s)/12)
  have hx : x^2 = (3+s)/6 := Real.sq_sqrt (by positivity)
  have hy : y^2 = (3-s)/12 := Real.sq_sqrt (by nlinarith)
  have hxy : 4*x^2*y^2 = 1/3 := by
    linear_combination 4*y^2*hx + (2*(3+s)/3)*hy - hs/18
  refine ⟨⟨x,0⟩, ⟨y,y⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  · nlinarith
  · linear_combination hxy
  · rw [show x*x-(y*y+y*y) = s/3 by linarith]
    nlinarith
  · linear_combination hxy
