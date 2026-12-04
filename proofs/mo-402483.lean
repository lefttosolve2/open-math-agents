import OMAStatements.S_mo_402483

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hpos hf hg
  have hne : f x ≠ 0 := ne_of_gt hpos
  refine ⟨hf.inv hne, ?_, ?_⟩
  · have hsquare : HasDerivAt (fun t => (f t) ^ 2) (2 * f x * g x) x := by
      simpa using hf.fun_pow 2
    have hneg : HasDerivAt (fun t => -(g t)) (-b) x := hg.neg
    have hcoeff : (-b * (f x) ^ 2 - (-(g x)) * (2 * f x * g x)) / ((f x) ^ 2) ^ 2 =
        (2 * (g x) ^ 2 - f x * b) / (f x) ^ 3 := by
      field_simp [hne]
      ring
    rw [← hcoeff]
    exact hneg.fun_div hsquare (pow_ne_zero 2 hne)
  · rw [le_div_iff₀ (pow_pos hpos 3), zero_mul, sub_nonneg]
