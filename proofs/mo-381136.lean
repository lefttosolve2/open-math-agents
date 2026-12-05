import OMAStatements.S_mo_381136
open OMA.S_mo_381136
namespace OMAAux_S_mo_381136

theorem main_aux : ∀ (n : ℕ) (r : ℝ), 0 < r →
    HasDerivAt (fun u : ℝ => (n : ℝ)/(r+u)) (-(n : ℝ)/r^2) 0 ∧
    (∀ u : ℝ, r+u ≠ 0 →
      (n : ℝ)/(r+u) - (n : ℝ)/r + ((n : ℝ)/r^2)*u =
        (n : ℝ)*u^2/(r^2*(r+u)))  := by
  intro n r hr
  have hr' : r ≠ 0 := hr.ne'
  constructor
  · have h : HasDerivAt (fun u : ℝ => r + u) 1 0 := (hasDerivAt_id (0:ℝ)).const_add r
    have := (hasDerivAt_const (0:ℝ) (n:ℝ)).fun_div h (by simpa using hr')
    refine this.congr_deriv ?_
    simp
  · intro u hu
    field_simp
    ring
end OMAAux_S_mo_381136

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by exact @OMAAux_S_mo_381136.main_aux
