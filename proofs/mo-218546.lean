import OMAStatements.S_mo_218546

-- Problem: cayley transformation of bounded symmetric domain
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_218546.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hne : (1 - z) ≠ 0 := by
    intro h
    have hz1 : z = 1 := by linear_combination -h
    rw [hz1] at hz
    simp at hz
  have hpos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hne
  have key : (Complex.I * (1 + z) / (1 - z)).im
      = (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
    rw [Complex.div_im, ← sub_div]
    congr 1
    simp [Complex.normSq_apply] <;> ring
  rw [key]
  exact div_pos (by linarith) hpos
