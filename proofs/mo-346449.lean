import OMAStatements.S_mo_346449

theorem OMA.solution : type_of% @OMA.S_mo_346449.main := by
  intro a b ha hb
  constructor
  · rw [div_le_iff₀ ha, abs_le]
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg (a-b), sq_nonneg (a+b)]
    · intro h
      rcases h with ⟨h1,h2⟩
      nlinarith [mul_nonneg (show 0 ≤ a+b by linarith) (show 0 ≤ a-b by linarith)]
  · dsimp
    have hs : 0 ≤ Real.sqrt (a^2+4*b^2) := Real.sqrt_nonneg _
    have hsq : (Real.sqrt (a^2+4*b^2))^2 = a^2+4*b^2 := Real.sq_sqrt (by positivity)
    have hgt : a < Real.sqrt (a^2+4*b^2) := by nlinarith [sq_pos_of_ne_zero hb]
    constructor
    · linarith
    · nlinarith