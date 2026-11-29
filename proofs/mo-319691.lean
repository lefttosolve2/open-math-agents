import OMAStatements.S_mo_319691

open OMA.S_mo_319691

-- Same idea: p/q = (AB+1)/(B*B) with x = A/B, so |x - p/q| = 1/(B*B); all bounds reduce to 1/X ≤ 1/Y.
theorem OMA.solution : type_of% @OMA.S_mo_319691.main :=
  ⟨1/4, 1, 1, 6, by norm_num, one_pos, one_pos, fun n k hn _ => by
    refine ⟨(k+n^2)*(n^3+n^2)+1, (n^3+n^2)*(n^3+n^2), by positivity, .mul_right (by simp) (by simp), ?_, ?_, ?_⟩ <;> push_cast [div_div] <;> (try rw [add_div, mul_div_mul_right _ _ (by positivity), inputFraction, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]) <;> gcongr 1/?_ <;> norm_cast <;> nlinarith [Nat.pow_le_pow_right hn (by omega : 2 ≤ 3)]⟩
