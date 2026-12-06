import OMAStatements.S_mo_162919

-- At s = -1 the descent law forces v (shift (-1) p) = - v p, so the continuous,
-- nowhere-zero v on the connected space Fin 3 → ℝ would change sign: contradiction by IVT.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162919.main) := by
  intro h
  obtain ⟨a, v, _, hv, _, _, _, hs, hne⟩ := h (-1) (Or.inr rfl)
  have key : ∀ p, v (OMA.S_mo_162919.shift (-1) p) = - v p := by
    intro p
    have := hs p
    linarith
  have p : OMA.S_mo_162919.E := 0
  rcases lt_or_gt_of_ne (hne p) with hp | hp
  · have h0 : (0:ℝ) ∈ Set.Icc (v p) (v (OMA.S_mo_162919.shift (-1) p)) := by
      rw [key p]; constructor <;> linarith
    obtain ⟨q, hq⟩ := intermediate_value_univ p _ hv h0
    exact hne q hq
  · have h0 : (0:ℝ) ∈ Set.Icc (v (OMA.S_mo_162919.shift (-1) p)) (v p) := by
      rw [key p]; constructor <;> linarith
    obtain ⟨q, hq⟩ := intermediate_value_univ _ p hv h0
    exact hne q hq
