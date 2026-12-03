import OMAStatements.S_mo_124612

namespace OMA.P_mo_124612
open OMA.S_mo_124612

theorem solution : ∀ b t : ℝ, 0 < b →
  HasDerivAt (fun s : ℝ => Real.exp (-b*s)) (-b*Real.exp (-b*t)) t ∧
  (t ≠ 0 → Real.log |Real.exp (-b*t)| / t = -b) := by
  intro b t _
  constructor
  · exact ((hasDerivAt_id t).const_mul (-b)).exp.congr_deriv (by simp; ring)
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp [ht]

end OMA.P_mo_124612

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := OMA.P_mo_124612.solution
