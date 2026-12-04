import OMAStatements.S_arxiv_2505_09535

open OMA.S_arxiv_2505_09535

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_09535.main := by
  intro V _ _ B hsym z
  rcases z with ⟨x, y⟩
  have star_re (w : ℂ) : (star w).re = w.re := rfl
  have star_im (w : ℂ) : (star w).im = -w.im := rfl
  apply Complex.ext <;>
    simp only [hyperbolicPairing, tubeLift, conjugate, star_one,
      mul_one, one_mul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
      star_re, star_im, Complex.neg_re, Complex.neg_im,
      complexPairing, map_neg, hsym x y] <;> ring
