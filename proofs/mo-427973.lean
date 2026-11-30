import OMAStatements.S_mo_427973

theorem OMA.solution : type_of% @OMA.S_mo_427973.main := by
  constructor
  · intro q l hq
    have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
    constructor
    · rintro ⟨h1, h2⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    · intro h
      have h3 : (l - q - 1) ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by nlinarith
      obtain ⟨h4, h5⟩ := abs_le_of_sq_le_sq' h3 (by positivity)
      constructor <;> linarith
  · intro q l
    ring
