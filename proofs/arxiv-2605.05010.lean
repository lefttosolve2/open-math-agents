import OMAStatements.S_arxiv_2605_05010
import Mathlib

lemma quot_aux (N Den : ℝ → ℝ) (N' D' t : ℝ) (hN : HasDerivAt N N' t) (hD : HasDerivAt Den D' t)
    (hd : Den t ≠ 0) (hz : N' * Den t - N t * D' = 0) :
    HasDerivAt (fun u => N u / Den u) 0 t := by
  have h := hN.fun_div hD hd
  rw [hz, zero_div] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y t hd hx hy
    have hN : HasDerivAt (fun u => x u ^ 2 + y u ^ 2) _ t := (hx.fun_pow 2).fun_add (hy.fun_pow 2)
    have hD : HasDerivAt (fun u => 1 + 2 * x u * y u) _ t :=
      ((hx.const_mul 2).fun_mul hy).const_add 1
    refine quot_aux _ _ _ _ t hN hD hd ?_
    norm_num
    ring
  · intro x y t hd hx hy
    have hN : HasDerivAt (fun u => (x u ^ 2 + y u ^ 2) ^ 2) _ t :=
      ((hx.fun_pow 2).fun_add (hy.fun_pow 2)).fun_pow 2
    have hD : HasDerivAt (fun u => 1 + 4 * x u * y u) _ t :=
      ((hx.const_mul 4).fun_mul hy).const_add 1
    refine quot_aux _ _ _ _ t hN hD hd ?_
    norm_num
    ring
  · intro x y t hd hx hy
    have hN : HasDerivAt (fun u => x u ^ 2 + y u ^ 2 - 4 * x u ^ 4 + 4 * x u ^ 6) _ t :=
      (((hx.fun_pow 2).fun_add (hy.fun_pow 2)).fun_sub ((hx.fun_pow 4).const_mul 4)).fun_add
        ((hx.fun_pow 6).const_mul 4)
    have hD : HasDerivAt (fun u => (-1 + 3 * x u ^ 2) ^ 3) _ t :=
      (((hx.fun_pow 2).const_mul 3).const_add (-1)).fun_pow 3
    refine quot_aux _ _ _ _ t hN hD (pow_ne_zero 3 hd) ?_
    norm_num
    ring
  · intro x y t hd hx hy
    have hN : HasDerivAt (fun u => x u ^ 2 + y u ^ 2 + 4 * x u ^ 4 + 4 * x u ^ 6) _ t :=
      (((hx.fun_pow 2).fun_add (hy.fun_pow 2)).fun_add ((hx.fun_pow 4).const_mul 4)).fun_add
        ((hx.fun_pow 6).const_mul 4)
    have hD : HasDerivAt (fun u => (1 + 3 * x u ^ 2) ^ 3) _ t :=
      (((hx.fun_pow 2).const_mul 3).const_add 1).fun_pow 3
    have hpos : (1 + 3 * x t ^ 2) ≠ 0 := by positivity
    refine quot_aux _ _ _ _ t hN hD (pow_ne_zero 3 hpos) ?_
    norm_num
    ring
  · intro A B C D ω hDpos hω x y t hd hx hy
    have h : HasDerivAt (fun u => 4 * (D * x u + A * y u) ^ 2 + 8 * D * (C * x u - B * y u)
        + y u ^ 2 * ω ^ 2) _ t :=
      (((((hx.const_mul D).fun_add (hy.const_mul A)).fun_pow 2).const_mul 4).fun_add
        (((hx.const_mul C).fun_sub (hy.const_mul B)).const_mul (8 * D))).fun_add
        ((hy.fun_pow 2).mul_const (ω ^ 2))
    convert h using 1
    have hD0 : D ≠ 0 := hDpos.ne'
    field_simp
    ring
