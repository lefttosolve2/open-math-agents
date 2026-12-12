import OMAStatements.S_mo_320464

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  rw [Finset.mem_filter] at hx hy
  have hroot : IsRoot p x := hx.2
  have hfac := (mul_divByMonic_eq_iff_isRoot (p := p) (a := x)).2 hroot
  rcases hp.isUnit_or_isUnit hfac.symm with h | h
  · exact absurd h (not_isUnit_X_sub_C x)
  · obtain ⟨r, hr, hrq⟩ := Polynomial.isUnit_iff.1 h
    have hy2 := hy.2
    rw [← hfac, ← hrq, eval_mul, eval_sub, eval_X, eval_C, eval_C] at hy2
    have hr0 : r ≠ 0 := hr.ne_zero
    have : y - x = 0 := by
      rcases mul_eq_zero.1 hy2 with h' | h'
      · exact h'
      · exact absurd h' hr0
    linarith
