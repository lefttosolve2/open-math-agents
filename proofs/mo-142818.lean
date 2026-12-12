import OMAStatements.S_mo_142818

/-- On the interval `(5, 7)` the cubic `x^3 - 112x + 400` is strictly negative, so the
displayed elliptic integrand has no real square root there.  Writing `x = 6 + u` with
`|u| < 1` gives `u^3 + 18u^2 - 4u - 56 < 1 + 18 + 4 - 56 = -33 < 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_142818.main := by
  refine ⟨5, 7, by norm_num, by norm_num, ?_⟩
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  rintro ⟨s, hs, hs2⟩
  have hneg : x ^ 3 - 112 * x + 400 < 0 := by nlinarith [sq_nonneg (x - 6)]
  nlinarith [sq_nonneg s]