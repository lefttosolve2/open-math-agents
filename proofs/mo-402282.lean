import OMAStatements.S_mo_402282

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  have hflt : FermatLastTheoremWith ℚ n :=
    (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremFour).mono h4
  have hev : Even n := (even_iff_two_dvd).mpr (dvd_trans ⟨2, rfl⟩ h4)
  have hn0 : n ≠ 0 := by omega
  have unit : ∀ z : ℚ, z ^ n = 1 → z = 1 ∨ z = -1 := by
    intro z hz
    have h1 : |z| ^ n = 1 := by rw [pow_abs, hz, abs_one]
    have h2 : |z| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg z) hn0).mp h1
    exact abs_eq (zero_le_one) |>.mp h2
  constructor
  · intro h
    by_cases hx : x = 0
    · left
      refine ⟨hx, unit y ?_⟩
      rw [hx, zero_pow hn0, zero_add] at h
      exact h
    · by_cases hy : y = 0
      · right
        refine ⟨hy, unit x ?_⟩
        rw [hy, zero_pow hn0, add_zero] at h
        exact h
      · exact absurd (by rw [one_pow]; exact h) (hflt x y 1 hx hy one_ne_zero)
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;>
      simp [zero_pow hn0, hev.neg_one_pow]
