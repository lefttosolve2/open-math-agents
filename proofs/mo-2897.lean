import OMAStatements.S_mo_2897

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  let s : ℝ := Real.sqrt (1/3)
  let x : ℝ := Real.sqrt ((1+s)/2)
  let y : ℝ := Real.sqrt ((1-s)/4)
  have hs : s^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hsn : 0 ≤ s := Real.sqrt_nonneg _
  have hsl : s ≤ 1 := by nlinarith
  have hx : x^2 = (1+s)/2 := Real.sq_sqrt (by linarith)
  have hy : y^2 = (1-s)/4 := Real.sq_sqrt (by linarith)
  have hab : 4*(x^2*y^2) = 1/3 := by rw [hx,hy]; nlinarith only [hs]
  refine ⟨⟨x,0⟩, ⟨y,y⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Complex.normSq_apply, Complex.star_def, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring_nf at hx hy hs hab ⊢
    first | linarith only [hx,hy] | linarith only [hab] | nlinarith only [hx,hy,hs]