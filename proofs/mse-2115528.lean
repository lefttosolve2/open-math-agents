import OMAStatements.S_mse_2115528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2115528.main := by
  intro a b c h
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x : ℝ => a * x ^ 3 / 3 + b * x ^ 2 / 2 + c * x) (a * x ^ 2 + b * x + c) x := by
    intro x _
    have h3 := ((hasDerivAt_pow 3 x).const_mul a).div_const 3
    have h2 := ((hasDerivAt_pow 2 x).const_mul b).div_const 2
    have h1 := (hasDerivAt_id' x).const_mul c
    convert (h3.add h2).add h1 using 1 <;> first | rfl | (funext y; ring) | (norm_num; done) | (norm_num; ring) | (push_cast; ring) | (funext y; simp; ring) | (simp; ring)
  obtain ⟨t, ht, h0⟩ := exists_hasDerivAt_eq_zero (by norm_num : (0 : ℝ) < 1)
    (by fun_prop) (by norm_num; linarith) hd
  exact ⟨t, Set.Ioo_subset_Icc_self ht, h0⟩
