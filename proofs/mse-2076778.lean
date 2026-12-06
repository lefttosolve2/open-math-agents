import OMAStatements.S_mse_2076778

open OMA.S_mse_2076778

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  have hc0 : cell 0 = (0, 0) := rfl
  have hc1 : cell 1 = (1, 0) := rfl
  have hc2 : cell 2 = (2, 0) := rfl
  have hc3 : cell 3 = (0, 1) := rfl
  have hc4 : cell 4 = (1, 1) := rfl
  intro x y
  let m : ℤ := (2 * x + y) % 5
  let r : Fin 5 :=
    if m = 0 then 0 else
    if m = 2 then 1 else
    if m = 4 then 2 else
    if m = 1 then 3 else 4
  let i : ℤ := (2 * (x - (cell r).1) + (y - (cell r).2)) / 5
  let j : ℤ := (-(x - (cell r).1) + 2 * (y - (cell r).2)) / 5
  refine ⟨(r, i, j), ?_, ?_⟩
  · dsimp [place]
    have hm_cases : m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 1 ∨ m = 3 := by
      dsimp [m]
      omega
    rcases hm_cases with hm | hm | hm | hm | hm
    · have hr : r = 0 := by simp [r, hm]
      dsimp [i, j]
      rw [hr, hc0]
      ext <;> dsimp [m] at hm <;> omega
    · have hr : r = 1 := by simp [r, hm]
      dsimp [i, j]
      rw [hr, hc1]
      ext <;> dsimp [m] at hm <;> omega
    · have hr : r = 2 := by simp [r, hm]
      dsimp [i, j]
      rw [hr, hc2]
      ext <;> dsimp [m] at hm <;> omega
    · have hr : r = 3 := by simp [r, hm]
      dsimp [i, j]
      rw [hr, hc3]
      ext <;> dsimp [m] at hm <;> omega
    · have hr : r = 4 := by simp [r, hm]
      dsimp [i, j]
      rw [hr, hc4]
      ext <;> dsimp [m] at hm <;> omega
  · rintro ⟨⟨rv, hrv⟩, i', j'⟩ h'
    simp only [place, Prod.mk.injEq] at h'
    rcases h' with ⟨hx, hy⟩
    have hm_eq : m = (2 * (cell ⟨rv, hrv⟩).1 + (cell ⟨rv, hrv⟩).2) % 5 := by
      dsimp [m]
      omega
    have hr_eq : (⟨rv, hrv⟩ : Fin 5) = r := by
      interval_cases rv
      · rw [show (⟨0, hrv⟩ : Fin 5) = 0 from rfl] at hm_eq ⊢
        rw [hc0] at hm_eq
        simp [r, hm_eq]
      · rw [show (⟨1, hrv⟩ : Fin 5) = 1 from rfl] at hm_eq ⊢
        rw [hc1] at hm_eq
        simp [r, hm_eq]
      · rw [show (⟨2, hrv⟩ : Fin 5) = 2 from rfl] at hm_eq ⊢
        rw [hc2] at hm_eq
        simp [r, hm_eq]
      · rw [show (⟨3, hrv⟩ : Fin 5) = 3 from rfl] at hm_eq ⊢
        rw [hc3] at hm_eq
        simp [r, hm_eq]
      · rw [show (⟨4, hrv⟩ : Fin 5) = 4 from rfl] at hm_eq ⊢
        rw [hc4] at hm_eq
        simp [r, hm_eq]
    rw [hr_eq] at hx hy
    refine Prod.ext hr_eq (Prod.ext ?_ ?_) <;> dsimp [i, j] <;> omega
