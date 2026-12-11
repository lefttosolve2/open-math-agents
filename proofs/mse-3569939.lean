import OMAStatements.S_mse_3569939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3569939.main := by
  intro m n hm hn
  have key : AddSubgroup.zmultiples m ⊓ AddSubgroup.zmultiples n = AddSubgroup.zmultiples (lcm m n) := by
    ext x
    rw [AddSubgroup.mem_inf, Int.mem_zmultiples_iff, Int.mem_zmultiples_iff, Int.mem_zmultiples_iff, lcm_dvd_iff]
  refine ⟨key, fun hbot => ?_⟩
  have hmem : m * n ∈ AddSubgroup.zmultiples m ⊓ AddSubgroup.zmultiples n := by
    rw [AddSubgroup.mem_inf, Int.mem_zmultiples_iff, Int.mem_zmultiples_iff]
    exact ⟨dvd_mul_right m n, dvd_mul_left n m⟩
  rw [hbot, AddSubgroup.mem_bot] at hmem
  exact mul_ne_zero hm hn hmem
