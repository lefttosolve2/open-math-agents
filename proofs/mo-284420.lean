import OMAStatements.S_mo_284420

theorem OMA.solution : type_of% @OMA.S_mo_284420.main := by
  intro a b c x₁ x₂ ha hc hb
  constructor
  · intro y
    have e : a*x₁^2+2*b*x₁*y+c*y^2 -
        (a*x₁^2+2*b*x₁*(-b*x₁/c)+c*(-b*x₁/c)^2) = c*(y+b*x₁/c)^2 := by
      field_simp <;> ring
    exact sub_nonneg.mp (e.symm ▸ mul_nonneg hc.le (sq_nonneg _))
  · rw [show -b*x₂/c - (-b*x₁/c) = -(b/c)*(x₂-x₁) by ring,abs_mul,abs_neg]
