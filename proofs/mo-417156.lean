import OMAStatements.S_mo_417156

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos
  simp only
  have hs : HasDerivAt (fun s => (x s) ^ 2 + (y s) ^ 2) (2 * x t * dx + 2 * y t * dy) t :=
    ((hx.pow 2).add (hy.pow 2)).congr_deriv (by norm_num)
  have hr := hs.sqrt hpos.ne'
  have hrpos : 0 < Real.sqrt ((x t) ^ 2 + (y t) ^ 2) := Real.sqrt_pos.mpr hpos
  refine ⟨hx.div hr hrpos.ne', hy.div hr hrpos.ne', ?_⟩
  rw [div_pow, div_pow, Real.sq_sqrt hpos.le]
  field_simp
