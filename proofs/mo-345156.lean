import OMAStatements.S_mo_345156

-- Problem: mo-345156
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hb : ∀ x y : ℝ, HasDerivAt (fun t => OMA.S_mo_345156.f (t,y)) (4*x*(x^2+y^2)) x := fun x y =>
    ((((hasDerivAt_id x).pow 2).add_const (y^2)).pow 2).congr_deriv (by simp <;> ring)
  have hb2 : ∀ x y : ℝ, HasDerivAt (fun t => OMA.S_mo_345156.f (x,t)) (4*y*(x^2+y^2)) y := fun x y =>
    ((((hasDerivAt_id y).pow 2).const_add (x^2)).pow 2).congr_deriv (by simp <;> ring)
  have hz : ∀ x y : ℝ, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := fun x y h =>
    ⟨(pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg x, sq_nonneg y]), (pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg x, sq_nonneg y])⟩
  refine ⟨by unfold OMA.S_mo_345156.f; fun_prop, fun x y => ⟨hb x y, hb2 x y⟩, fun x y => ⟨?_, ?_, ?_, ?_⟩, fun x y => ?_, ?_, ?_⟩
  · show 0 ≤ (x^2 + y^2)^2; positivity
  · show (x^2 + y^2)^2 = 0 ↔ x = 0 ∧ y = 0
    constructor
    · intro h; exact hz x y ((pow_eq_zero_iff two_ne_zero).1 h)
    · rintro ⟨rfl, rfl⟩; norm_num
  · intro h; show (x^2 + y^2)^2 ≤ 1; exact pow_le_one₀ (by positivity) h
  · intro h; show (x^2 + y^2)^2 = 1; rw [h]; norm_num
  · constructor
    · rintro ⟨h1, h2⟩
      have h3 : (x^2+y^2)^2 = 0 := by linear_combination (x/4) * h1 + (y/4) * h2
      exact hz x y ((pow_eq_zero_iff two_ne_zero).1 h3)
    · rintro ⟨rfl, rfl⟩; norm_num
  · have e : (fun x => deriv (fun t => OMA.S_mo_345156.f (t,0)) x) = fun x => 4*x*(x^2+0^2) := funext fun x => (hb x 0).deriv
    rw [e]
    exact ((((hasDerivAt_id (0:ℝ)).const_mul 4).mul (((hasDerivAt_id (0:ℝ)).pow 2).add_const ((0:ℝ)^2))).congr_deriv (by simp)).deriv
  · have e : (fun y => deriv (fun t => OMA.S_mo_345156.f (0,t)) y) = fun y => 4*y*(0^2+y^2) := funext fun y => (hb2 0 y).deriv
    rw [e]
    exact ((((hasDerivAt_id (0:ℝ)).const_mul 4).mul (((hasDerivAt_id (0:ℝ)).pow 2).const_add ((0:ℝ)^2))).congr_deriv (by simp)).deriv
