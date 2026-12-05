import OMAStatements.S_mo_128108
import Mathlib.Tactic.Abel

theorem OMA.solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  simp only [add_mul, mul_add, smul_mul_smul_comm, smul_sub, sub_smul,
    mul_comm c a, mul_comm c b, mul_comm d a, mul_comm d b]
  abel
