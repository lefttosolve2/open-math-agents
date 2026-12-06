import OMAStatements.S_mo_392481

theorem OMA.solution : type_of% @OMA.S_mo_392481.main := by
  intro p hp htwo
  have hodd : Odd p := hp.odd_of_ne_two htwo
  obtain ⟨k, hk⟩ := hodd
  have hpz : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  have hkz : 1 ≤ (k : ℤ) := by
    have := hp.two_le
    omega
  have he : ((p : ℤ) - 1) / 2 = (k : ℤ) := by omega
  refine ⟨⟨k, by omega, ?_, ?_⟩, ?_⟩
  · rw [← hpz]
  · rw [he, abs_of_nonneg (by omega), max_eq_right hkz]
  · rintro m ⟨x, hx, hd, rfl⟩
    have hpabs : (p : ℤ) ≤ |2 * x + 1| :=
      Int.le_of_dvd (abs_pos.mpr hx) (by rcases hd with ⟨a, ha⟩; rw [ha, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p : ℤ))]; exact dvd_mul_right _ _)
    rw [he]
    grind [abs_eq_max_neg]
