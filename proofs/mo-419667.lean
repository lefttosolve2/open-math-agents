import OMAStatements.S_mo_419667

namespace OMA.P_mo_419667

open OMA.S_mo_419667

theorem solution : ∀ (u v : ℝ) (h1 : v + u^2 / (1 * Real.sqrt 1) + 1 = 0)
    (h4 : v + u^2 / (4 * Real.sqrt 4) + 1 = 0),
    u = 0 ∧ v = -1 := by
  intro u v h1 h4
  have hs1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have hs4 : Real.sqrt 4 = 2 := by norm_num
  rw [hs1] at h1
  rw [hs4] at h4
  have hu2 : u ^ 2 = 0 := by linarith
  have hu : u = 0 := eq_zero_of_pow_eq_zero hu2
  subst hu
  exact ⟨rfl, by linarith⟩

end OMA.P_mo_419667

theorem OMA.solution : type_of% @OMA.S_mo_419667.main := OMA.P_mo_419667.solution
