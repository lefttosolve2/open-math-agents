import OMAStatements.S_mo_255022

open OMA.S_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  refine ⟨?_, by ring⟩
  unfold S
  have h1' : p + q * y * x - x ≠ 0 := by rwa [mul_assoc, mul_comm y x, ← mul_assoc]
  have h2' : p + q * y * x - y ≠ 0 := by rwa [mul_assoc, mul_comm y x, ← mul_assoc]
  rw [neg_div, neg_div, neg_mul_neg, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h1 h1')]
  ring
