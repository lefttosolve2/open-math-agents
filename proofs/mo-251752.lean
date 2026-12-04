import OMAStatements.S_mo_251752
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_251752.main := by
  refine ⟨fun k j X t ht => ?_, fun i _ => if i = 0 then 1 else 0, fun _ => 0, 1, 0, one_pos, fun _ => continuous_const, continuous_const, fun ⟨a, _, _, h⟩ => by simp at h⟩
  intro L r hr a
  have h0 : L a = 0 := by
    rcases hr with h | rfl
    · simp [L, a, h.symm]
    · simp [L, Subsingleton.elim _ j]
  refine ⟨fun i => by simp [a]; split_ifs <;> norm_num, by simp [a], h0, fun b hb hs => h0 ▸ intervalIntegral.integral_nonneg ht fun s _ => mul_nonneg ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)⟩
  linarith [Finset.sum_erase_add _ b (Finset.mem_univ j), hb j]
