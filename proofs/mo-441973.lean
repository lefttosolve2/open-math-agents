import OMAStatements.S_mo_441973

namespace OMA.P_mo_441973

open OMA.S_mo_441973

theorem solution :
    (0 : ℝ)^2 - (0 : ℝ)^2 * (0 - 1) = 0 ∧
    HasDerivAt (fun x : ℝ => (0 : ℝ)^2 - x^2 * (x - 1)) 0 0 ∧
    HasDerivAt (fun y : ℝ => y^2 - (0 : ℝ)^2 * (0 - 1)) 0 0 ∧
    ∀ x y : ℝ, y^2 - x^2 * (x - 1) = x^2 + y^2 - x^3 := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · have h1 : HasDerivAt (fun x : ℝ => x ^ 2 * (x - 1)) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).sub_const 1)).congr_deriv (by simp)
    exact (h1.const_sub ((0 : ℝ) ^ 2)).congr_deriv (by simp)
  · exact ((hasDerivAt_pow 2 (0 : ℝ)).sub_const ((0 : ℝ) ^ 2 * (0 - 1))).congr_deriv (by simp)

end OMA.P_mo_441973

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := OMA.P_mo_441973.solution
