import OMAStatements.S_mo_275590

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  · intro x y
    constructor
    · have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
      have h2 : HasDerivAt (fun _ : ℝ => y ^ 2) 0 x := hasDerivAt_const x (y ^ 2)
      have ha : HasDerivAt (fun u : ℝ => u ^ 2 + y ^ 2) (2 * x ^ 1 + 0) x := h1.add h2
      simpa using ha
    · have h1 : HasDerivAt (fun _ : ℝ => x ^ 2) 0 y := hasDerivAt_const y (x ^ 2)
      have h2 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * y ^ 1) y := hasDerivAt_pow 2 y
      have ha : HasDerivAt (fun v : ℝ => x ^ 2 + v ^ 2) (0 + 2 * y ^ 1) y := h1.add h2
      simpa using ha
  · intro x y r hr hxy
    by_contra h
    push Not at h
    rcases h with ⟨hx, hy⟩
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    nlinarith
