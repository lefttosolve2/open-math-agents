import OMAStatements.S_arxiv_2605_05010

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y t h hx hy
    have hd := ((hx.const_mul 2).mul hy).const_add 1
    have hH := ((hx.pow 2).add (hy.pow 2)).div hd h
    refine hH.congr_deriv (div_eq_zero_iff.mpr (Or.inl ?_))
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · intro x y t h hx hy
    have hd := ((hx.const_mul 4).mul hy).const_add 1
    have hH := (((hx.pow 2).add (hy.pow 2)).pow 2).div hd h
    refine hH.congr_deriv (div_eq_zero_iff.mpr (Or.inl ?_))
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · intro x y t h hx hy
    have hd := (((hx.pow 2).const_mul 3).const_add (-1)).pow 3
    have hn := (((hx.pow 2).add (hy.pow 2)).sub ((hx.pow 4).const_mul 4)).add
      ((hx.pow 6).const_mul 4)
    have hH := hn.div hd (pow_ne_zero 3 h)
    refine hH.congr_deriv (div_eq_zero_iff.mpr (Or.inl ?_))
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  · intro x y t _ hx hy
    have hd := (((hx.pow 2).const_mul 3).const_add 1).pow 3
    have hn := (((hx.pow 2).add (hy.pow 2)).add ((hx.pow 4).const_mul 4)).add
      ((hx.pow 6).const_mul 4)
    have hp : 1 + 3 * x t ^ 2 ≠ 0 := by positivity
    have hH := hn.div hd (pow_ne_zero 3 hp)
    refine hH.congr_deriv (div_eq_zero_iff.mpr (Or.inl ?_))
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  · intro A B C D ω hD _ x y t _ hx hy
    have hq := (((hx.const_mul D).add (hy.const_mul A)).pow 2).const_mul 4
    have hl := ((hx.const_mul C).sub (hy.const_mul B)).const_mul (8 * D)
    have hy2 := (hy.pow 2).mul_const (ω ^ 2)
    refine ((hq.add hl).add hy2).congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp [ne_of_gt hD]
    ring
