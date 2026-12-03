import OMAStatements.S_arxiv_2605_05010

open OMA.S_arxiv_2605_05010 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y t hdom hx hy
    have hN := (hx.pow 2).add (hy.pow 2)
    have hD := ((hx.const_mul 2).mul hy).const_add 1
    have h := hN.div hD hdom
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    rw [div_eq_zero_iff]; left
    norm_num
    ring
  · intro x y t hdom hx hy
    have hN := ((hx.pow 2).add (hy.pow 2)).pow 2
    have hD := ((hx.const_mul 4).mul hy).const_add 1
    have h := hN.div hD hdom
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    rw [div_eq_zero_iff]; left
    norm_num
    ring
  · intro x y t hdom hx hy
    have hN := (((hx.pow 2).add (hy.pow 2)).sub ((hx.pow 4).const_mul 4)).add
      ((hx.pow 6).const_mul 4)
    have hD := (((hx.pow 2).const_mul 3).const_add (-1)).pow 3
    have h := hN.div hD (pow_ne_zero 3 hdom)
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    rw [div_eq_zero_iff]; left
    norm_num
    ring
  · intro x y t _ hx hy
    have hdom : (1 + 3 * x t ^ 2) ^ 3 ≠ 0 := by positivity
    have hN := (((hx.pow 2).add (hy.pow 2)).add ((hx.pow 4).const_mul 4)).add
      ((hx.pow 6).const_mul 4)
    have hD := (((hx.pow 2).const_mul 3).const_add 1).pow 3
    have h := hN.div hD hdom
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    rw [div_eq_zero_iff]; left
    norm_num
    ring
  · intro A B C D ω hD hω x y t _ hx hy
    have h1 := (((hx.const_mul D).add (hy.const_mul A)).pow 2).const_mul 4
    have h2 := ((hx.const_mul C).sub (hy.const_mul B)).const_mul (8 * D)
    have h3 := (hy.pow 2).mul_const (ω ^ 2)
    have h := (h1.add h2).add h3
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
