import OMAStatements.S_mo_404703

theorem OMA.solution : type_of% @OMA.S_mo_404703.main := by
  intro p
  constructor
  · intro hd
    have hs : p ^ 2 + 1 ∣ p ^ 2 := dvd_pow hd (by decide)
    have ho : p ^ 2 + 1 ∣ (1 : ℤ) := by
      simpa using dvd_sub (dvd_refl (p ^ 2 + 1)) hs
    have hle : p ^ 2 + 1 ≤ 1 := Int.le_of_dvd (by decide) ho
    exact sq_eq_zero_iff.mp (le_antisymm (by omega) (sq_nonneg p))
  · rintro rfl
    exact dvd_zero _
