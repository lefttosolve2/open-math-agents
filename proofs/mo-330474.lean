import OMAStatements.S_mo_330474

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have habpos : 0 < a^2+b^2 := by
    rcases hab with ha | hb
    · have ha2 : 0 < a^2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg b]
    · have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg a]
  have hnorm (m n : ℤ) : (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) := by ring
  refine ⟨hnorm, ?_, ?_⟩
  · intro m n hmn
    have hmnp : 1 ≤ m^2+n^2 := by
      rcases hmn with hm | hn
      · have hs : 0 < m^2 := sq_pos_of_ne_zero hm
        nlinarith [sq_nonneg n]
      · have hs : 0 < n^2 := sq_pos_of_ne_zero hn
        nlinarith [sq_nonneg m]
    rw [hnorm]
    nlinarith [mul_nonneg (le_of_lt habpos) (sub_nonneg.mpr hmnp)]
  · intro m n h1 h2
    have hzero : (a^2+b^2)*(m^2+n^2)=0 := by
      rw [← hnorm, h1, h2]; ring
    have hmn : m^2+n^2=0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt habpos)
    constructor <;> nlinarith [sq_nonneg m, sq_nonneg n]