import OMAStatements.S_mo_210195

theorem OMA.solution : type_of% @OMA.S_mo_210195.main := by
  intro c x y
  have hz (z : ℝ) (h : (100 : ℝ) * z ^ 99 = 0) : z = 0 := by
    by_contra hn
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) h
  constructor
  · rintro ⟨h, hx, hy⟩
    have hx' : x = 0 := hz x hx
    have hy' : y = 0 := hz y hy
    exact ⟨hx', hy', by simpa [hx', hy'] using h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
