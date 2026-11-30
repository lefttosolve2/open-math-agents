import OMAStatements.S_mo_332885

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  refine ⟨⟨⟨1, 1⟩, rfl, by norm_num [Zsqrtd.norm]⟩, ?_⟩
  intro ⟨a, b⟩ h
  have hnorm : a * a - 3 * b * b = -1 := by
    have : Zsqrtd.norm (⟨a, b⟩ : ℤ√3) = a * a - 3 * b * b := by
      simp [Zsqrtd.norm]
    linarith
  have hmod : (a * a - 3 * b * b) % 3 = (-1 : ℤ) % 3 := by rw [hnorm]
  set r := a % 3
  have hr0 : 0 ≤ r := Int.emod_nonneg a (by norm_num)
  have hr1 : r < 3 := Int.emod_lt_of_pos a (by norm_num)
  have hsq : (a * a) % 3 = (r * r) % 3 := by rw [Int.mul_emod]
  have h3 : (a * a - 3 * b * b) % 3 = (a * a) % 3 := by
    have : a * a - 3 * b * b = a * a + 3 * (-b * b) := by ring
    rw [this, Int.add_mul_emod_self_left]
  rw [h3, hsq] at hmod
  interval_cases r <;> norm_num at hmod
