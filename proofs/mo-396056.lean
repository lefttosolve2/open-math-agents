import OMAStatements.S_mo_396056
import Mathlib

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, by linarith, by linarith, ?_⟩
  intro x hx _
  have hn : x ≠ 0 := abs_pos.mp (lt_trans (half_pos hε) hx)
  rcases lt_or_gt_of_ne hn with h | h
  · have he : (fun y : ℝ => |y|) =ᶠ[nhds x] (fun y => -y) := by
      filter_upwards [gt_mem_nhds h] with y hy using abs_of_neg hy
    rw [he.deriv_eq]
    have hd : deriv (fun y : ℝ => -y) x = -1 := by
      convert (hasDerivAt_id x).neg.deriv using 1 <;> simp
    rw [hd]
    norm_num
  · have he : (fun y : ℝ => |y|) =ᶠ[nhds x] (fun y => y) := by
      filter_upwards [lt_mem_nhds h] with y hy using abs_of_pos hy
    rw [he.deriv_eq]
    have hd : deriv (fun y : ℝ => y) x = 1 := by
      simpa using (hasDerivAt_id x).deriv
    rw [hd]
    norm_num
