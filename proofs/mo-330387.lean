import OMAStatements.S_mo_330387

theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  let F : ℝ → ℝ := fun t =>
    ∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s
  change (∀ t ∈ Set.Icc (0 : ℝ) 1, F t = t) ∧
    (∀ t ≥ (1 : ℝ), F t = 1) ∧ ¬ DifferentiableAt ℝ F 1
  have leftFormula : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = t := by
    intro t ht
    calc
      F t = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        exact Set.indicator_of_mem (show s ∈ Set.Iic 1 from hs.2.trans ht.2) _
      _ = t := by simp [intervalIntegral.integral_const]
  have rightFormula : ∀ t ≥ (1 : ℝ), F t = 1 := by
    intro t ht
    have hcut : (1 : ℝ) ∈ Set.Icc 0 t := ⟨zero_le_one, ht⟩
    calc
      F t = ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_indicator hcut
      _ = 1 := by simp [intervalIntegral.integral_const]
  refine ⟨leftFormula, rightFormula, ?_⟩
  intro hd
  have hleft : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hright : (1 : ℝ) ∈ Set.Ici 1 := Set.mem_Ici.mpr le_rfl
  have leftDeriv : HasDerivWithinAt F 1 (Set.Icc 0 1) 1 :=
    (hasDerivWithinAt_id (1 : ℝ) (Set.Icc 0 1)).congr_of_mem leftFormula hleft
  have rightDeriv : HasDerivWithinAt F 0 (Set.Ici 1) 1 :=
    (hasDerivWithinAt_const 1 (Set.Ici (1 : ℝ)) (1 : ℝ)).congr_of_mem rightFormula hright
  have eqOne : deriv F 1 = 1 :=
    (uniqueDiffOn_Icc_zero_one 1 hleft).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt leftDeriv
  have eqZero : deriv F 1 = 0 :=
    (uniqueDiffOn_Ici 1 1 hright).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt rightDeriv
  exact one_ne_zero (eqOne.symm.trans eqZero)
