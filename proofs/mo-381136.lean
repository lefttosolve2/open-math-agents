import OMAStatements.S_mo_381136

namespace OMA.P_mo_381136
open OMA.S_mo_381136

theorem solution : ∀ (n : ℕ) (r : ℝ), 0 < r →
    HasDerivAt (fun u : ℝ => (n : ℝ)/(r+u)) (-(n : ℝ)/r^2) 0 ∧
    (∀ u : ℝ, r+u ≠ 0 →
      (n : ℝ)/(r+u) - (n : ℝ)/r + ((n : ℝ)/r^2)*u =
        (n : ℝ)*u^2/(r^2*(r+u))) := by
  intro n r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  constructor
  · have h1 : HasDerivAt (fun u : ℝ => r + u) (0 + 1) 0 :=
      (hasDerivAt_const 0 r).add (hasDerivAt_id 0)
    have h2 := (hasDerivAt_const 0 (n : ℝ)).div h1 (by simp [hr0])
    exact h2.congr_deriv (by field_simp [hr0]; ring)
  · intro u hru
    field_simp [hr0, hru]
    ring

end OMA.P_mo_381136

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := OMA.P_mo_381136.solution
