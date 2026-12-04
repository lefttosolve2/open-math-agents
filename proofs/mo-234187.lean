import OMAStatements.S_mo_234187

namespace OMA.P_mo_234187

open OMA.S_mo_234187

theorem solution : (∀ a b c d : ℝ, a*d-b*c = 1 → 2 ≤ a^2+b^2+c^2+d^2) ∧
    ((1:ℝ)^2+0^2+0^2+1^2 = 2) := by
  refine ⟨?_, by norm_num⟩
  intro a b c d h
  nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]

end OMA.P_mo_234187

theorem OMA.solution : type_of% @OMA.S_mo_234187.main := OMA.P_mo_234187.solution
