import OMAStatements.S_mo_455475

open IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_455475.main := by
  refine ⟨53, by norm_num, by norm_num, fun u hu hu1 => ?_⟩
  have h : u ^ 2 + u + 1 = 0 :=
    (mul_eq_zero.1 (by linear_combination hu : (u - 1) * (u ^ 2 + u + 1) = 0)).resolve_left
      (sub_ne_zero.2 hu1)
  have m (a b : ℚ) : (a : ℂ) + b * u ∈ ℚ⟮u⟯ :=
    add_mem (by simpa using algebraMap_mem ℚ⟮u⟯ a)
      (mul_mem (by simpa using algebraMap_mem ℚ⟮u⟯ b) (mem_adjoin_simple_self ℚ u))
  refine ⟨_, m (44163111 / 10125882) (43400767 / 10125882), _,
    m (-35245697 / 10125882) (-45721232 / 10125882), ?_⟩
  push_cast
  linear_combination
    (-24577850329193245 / 1845602753002632 * u + 37641676609614671 / 922801376501316) * h
