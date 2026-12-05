import OMAReductions.R_mo_386375_R1

-- Step mo-386375.R1.H1: hypothesis H1 of reduction mo-386375.R1
-- Credit: @markgoho
-- H1 := ∀ C : Set ℝ, IsU C → volume.real C < 1 / 10000 →   ∃ A : Set ℝ, IsU A ∧ volume.real A = 1 / 3 ∧ C ⊆ A ∧     A ∩ Icc 0 (1/3) = C ∩ Icc 0 (1/3)

theorem OMA.solution : OMA.R_mo_386375_R1.H1 := by
  exact OMA.R_mo_386375_R1.pad_allocation
