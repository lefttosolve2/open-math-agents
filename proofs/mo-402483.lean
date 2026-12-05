import OMAStatements.S_mo_402483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hp hf hg
  have hn := hp.ne'
  have h2 : HasDerivAt (fun t => f t ^ 2) (2 * f x * g x) x := by
    convert hf.pow 2 using 1 <;> first | rfl | norm_num | ring
  constructor
  · convert hf.inv hn using 1 <;> first | rfl | (field_simp [hn] <;> ring)
  constructor
  · convert hg.neg.div h2 (pow_ne_zero 2 hn) using 1 <;> first | rfl | (simp only [Pi.neg_apply]; field_simp [hn]; ring)
  · rw [le_div_iff₀ (pow_pos hp 3), zero_mul, sub_nonneg]
