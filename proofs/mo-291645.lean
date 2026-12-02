import OMAStatements.S_mo_291645

-- Problem: mo-291645
-- Upstream: formal-conjectures statements/mo-291645.lean (declaration OMA.S_mo_291645.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a commutes with (a+b), hence with its inverse c; then a c b = c a b = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro R _ a b c h1 h2 h3 h4
  have hca : c * a = a * c := by
    calc c * a = c * a * ((a + b) * c) := by rw [h3, mul_one]
      _ = c * (a * (a + b)) * c := by noncomm_ring
      _ = c * ((a + b) * a) * c := by rw [mul_add, add_mul, h1, h2]
      _ = c * (a + b) * a * c := by noncomm_ring
      _ = a * c := by rw [h4, one_mul]
  have key : a * c * b = 0 := by rw [← hca, mul_assoc, h1, mul_zero]
  calc a * c * a = a * c * a + a * c * b := by rw [key, add_zero]
    _ = a * (c * (a + b)) := by noncomm_ring
    _ = a := by rw [h4, mul_one]
