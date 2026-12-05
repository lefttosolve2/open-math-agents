import OMAStatements.S_mo_458817

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have hF : ∀ t, F t = if t = 0 then 1 else 0 := by
    intro t; by_cases ht : t = 0 <;> simp [F, ht]
  refine ⟨by rw [hF]; simp, fun hc => ?_⟩
  have h1 : Filter.Tendsto (fun n : ℕ => F (1/((n:ℝ)+1))) Filter.atTop (nhds (F 0)) :=
    hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat)
  have h2 : (fun n : ℕ => F (1/((n:ℝ)+1))) = fun _ => 0 := by
    funext n; rw [hF]; simp; positivity
  rw [h2, hF] at h1
  simp at h1
