import OMAStatements.S_mo_368321

-- Problem: Uniqueness of solution to Cauchy problem with quadratic nonlinearity (Cole-Hopf computation)
-- Upstream: formal-conjectures statements/mo-368321.lean:0 (declaration OMA.S_mo_368321.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Chain rule for exp (T s) and product rule for exp (f y) * g y.

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hT hTd
  constructor
  · have h := hTd.exp
    rwa [hT] at h
  · have h := ((hf x).exp).mul hg
    have e : Real.exp (f x) * (b + (g x) ^ 2) = Real.exp (f x) * g x * g x + Real.exp (f x) * b := by
      ring
    rw [e]
    exact h
