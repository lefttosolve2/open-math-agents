import OMAStatements.S_mo_87914

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  have hle : g ^ 2 ≤ f := by
    rw [hf]
    exact le_add_of_nonneg_right (sq_nonneg h)
  refine ⟨le_trans (sq_nonneg g) hle, hle, ?_⟩
  let s := Real.sqrt (f - g ^ 2)
  change h = s ∨ h = -s
  have hs : s ^ 2 = h ^ 2 := calc
    s ^ 2 = f - g ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hle)
    _ = h ^ 2 := by
      rw [hf]
      ring
  have hprod : (h - s) * (h + s) = 0 := calc
    _ = h ^ 2 - s ^ 2 := by ring
    _ = 0 := sub_eq_zero.mpr hs.symm
  rcases mul_eq_zero.mp hprod with hp | hp
  · exact Or.inl (sub_eq_zero.mp hp)
  · exact Or.inr (by linarith only [hp])
