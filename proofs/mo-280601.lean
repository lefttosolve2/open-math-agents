import OMAStatements.S_mo_280601

-- Problem: Isometric embedding of regular simplex into Riemannian manifold
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_280601.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s hs h
  have hc : s⁻¹ * s⁻¹ = 1 / 3 := by
    rw [← mul_inv, ← sq, h]; norm_num
  have hc2 : (s ^ 2)⁻¹ = 1 / 3 := by
    rw [h]; norm_num
  have hc3 : (s⁻¹) ^ 2 = 1 / 3 := by
    rw [sq]; exact hc
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩
    cases a <;> cases b <;>
      simp [OMA.S_mo_280601.p, Fin.sum_univ_three, div_eq_mul_inv] <;> nlinarith [hc, hc2, hc3]
  · rintro ⟨a, b⟩ ⟨c, d⟩ hij
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
        | exact absurd rfl hij
        | (simp [OMA.S_mo_280601.p, Fin.sum_univ_three, div_eq_mul_inv] <;>
            nlinarith [hc, hc2, hc3])
