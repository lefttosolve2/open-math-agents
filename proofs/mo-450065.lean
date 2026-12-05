import OMAStatements.S_mo_450065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro t ht
  rw [max_eq_right (sub_nonpos.mpr ht.2)]
  constructor
  · norm_num
  · have h := (hasDerivAt_const t (1/2 : ℝ)).sub ((hasDerivAt_id t).const_mul (9/4 : ℝ))
    convert h using 1 <;> norm_num [smul_eq_mul] <;> ext x <;> ring
    congr 1
    norm_num
