import OMAStatements.S_mo_289993

namespace OMA.P_mo_289993

theorem solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  let x : ℝ := ε / 2
  let a : ℝ := 2 / (3 * x)
  have hx : 0 < x := by dsimp only [x]; linarith
  have hderiv : ∀ z : ℝ, HasDerivAt (fun w : ℝ => w ^ 2 - a * w ^ 3) (2 * z - 3 * a * z ^ 2) z := by
    intro z
    have h1 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have h2 : HasDerivAt (fun w : ℝ => a * w ^ 3) (a * (3 * z ^ 2)) z := by
      simpa using (hasDerivAt_pow 3 z).const_mul a
    have h3 := h1.fun_sub h2
    rwa [show 2 * z - a * (3 * z ^ 2) = 2 * z - 3 * a * z ^ 2 by ring] at h3
  refine ⟨a, x, hx, by dsimp only [x]; linarith, ?_, ?_, ?_⟩
  · simpa using hderiv 0
  · have h0 : 2 * x - 3 * a * x ^ 2 = 0 := by
      dsimp only [a]
      field_simp [hx.ne']
      ring
    simpa [h0] using hderiv x
  · have h1 : HasDerivAt (fun z : ℝ => 2 * z) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun z : ℝ => 3 * a * z ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * a)
    simpa using h1.fun_sub h2

end OMA.P_mo_289993

theorem OMA.solution : type_of% @OMA.S_mo_289993.main :=
  OMA.P_mo_289993.solution
