import OMAStatements.S_mo_125470

-- Problem: mo-125470
-- Upstream: formal-conjectures statements/mo-125470.lean (declaration OMA.S_mo_125470.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. single x 1 * single y 1 = single (xy) 1 and single is injective; conversely a commutative group gives a commutative algebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by
  intro G _ _
  constructor
  · intro h x y
    have := h (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at this
    exact MonoidAlgebra.single_left_injective one_ne_zero this
  · intro h a b
    let _ : CommGroup G := { ‹Group G› with mul_comm := h }
    exact mul_comm a b
