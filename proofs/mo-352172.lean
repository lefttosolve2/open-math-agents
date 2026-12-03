import OMAStatements.S_mo_352172
import Mathlib

open OMA.S_mo_352172


theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  refine ⟨?_, ?_, ?_, by ring⟩
  · convert ((hasDerivAt_id t).const_mul (3*x)).const_sub (x^3) using 1 <;>
      first | rfl | (funext z; simp only [id]; ring) | (funext z; ring) | ring | (norm_num; ring) | norm_num
  · convert (hasDerivAt_pow 3 x).sub ((hasDerivAt_id x).const_mul (3*t)) using 1 <;>
      first | rfl | (funext z; simp only [id]; ring) | (funext z; ring) | ring | (norm_num; ring) | norm_num
  · convert ((hasDerivAt_pow 2 x).const_mul 3).sub_const (3*t) using 1 <;>
      first | rfl | (funext z; ring) | ring | (norm_num; ring) | norm_num
