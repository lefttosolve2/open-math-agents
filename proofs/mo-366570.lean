import OMAStatements.S_mo_366570

-- Problem: mo-366570
-- Upstream: formal-conjectures statements/mo-366570.lean (declaration OMA.S_mo_366570.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The deformed Jacobiator is quadratic in t; its derivative at 0 is the linear coefficient (HasDerivAt of a polynomial in t).
-/

theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by
  intro n b c x y z
  have e : (fun t => OMA.S_mo_366570.jac b c t x y z) = fun t =>
      (b x (b y z) + b y (b z x) + b z (b x y)) +
      t • (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y)) +
      (t ^ 2) • (c x (c y z) + c y (c z x) + c z (c x y)) := by
    funext t
    simp only [OMA.S_mo_366570.jac, OMA.S_mo_366570.deform, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  have h := (((hasDerivAt_id (0 : ℝ)).smul_const
      (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y))).const_add
      (b x (b y z) + b y (b z x) + b z (b x y))).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (c x (c y z) + c y (c z x) + c z (c x y)))
  exact h.congr_deriv (by simp)
