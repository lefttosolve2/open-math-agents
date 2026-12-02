import OMAStatements.S_mo_279514

-- Proof against a statement another account has sent (pull request 160887); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279514.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_279514.F; ring
  · unfold OMA.S_mo_279514.F
    constructor <;> intro h <;> linear_combination h
  · unfold OMA.S_mo_279514.F
    have h : HasDerivAt (fun v : ℂ => 2*v-3*y + 0*(v^2-3*y^2) - 0^2*y^3 + a*v*y*0 - 1) 2 x := by
      have h1 : HasDerivAt (fun v : ℂ => 2*v-3*y + 0*(v^2-3*y^2) - 0^2*y^3 + a*v*y*0 - 1) (2 * 1) x := by
        have e : (fun v : ℂ => 2*v-3*y + 0*(v^2-3*y^2) - 0^2*y^3 + a*v*y*0 - 1) = fun v => 2 * v + (-3*y - 1) := by
          funext v; ring
        rw [e]
        exact ((hasDerivAt_id x).const_mul 2).add_const _
      simpa using h1
    exact h.deriv
