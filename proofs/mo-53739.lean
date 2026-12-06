import OMAStatements.S_mo_53739

/-!
Proof of `OMA.S_mo_53739.main`:
Differentiating `(x + c)⁻¹` twice via `HasDerivAt.inv` and `HasDerivAt.pow` for `c > 0` and
`x ≥ 0` verifies `y'' = 2y³`, and `norm_num` checks the boundary values at `c = 1`.
-/

namespace OMA.Proof_mo_53739

theorem main : ∀ c : ℝ, 0 < c →
    (∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun y : ℝ => (y+c)⁻¹) (-((x+c)^2)⁻¹) x ∧
      HasDerivAt (fun y : ℝ => -((y+c)^2)⁻¹) (2*((x+c)⁻¹)^3) x) ∧
    ((0 : ℝ)+1)⁻¹ = 1 ∧ ((1 : ℝ)+1)⁻¹ = 1/2 ∧
    -(((0 : ℝ)+1)^2)⁻¹ = -1 := by
  intro c hc
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro x hx
  have hne : x + c ≠ 0 := by linarith
  constructor
  · have h1 := ((hasDerivAt_id' x).add_const c).inv hne
    exact h1.congr_deriv (by rw [neg_div, one_div])
  · have h2 := (((hasDerivAt_id' x).add_const c).pow 2).inv (pow_ne_zero 2 hne) |>.neg
    refine h2.congr_deriv ?_
    norm_num
    field_simp

end OMA.Proof_mo_53739

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := OMA.Proof_mo_53739.main
