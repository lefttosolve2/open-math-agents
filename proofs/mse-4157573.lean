import OMAStatements.S_mse_4157573

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have h1 : m ^ 2 % 4 = 1 := by
    have : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases this with h | h <;> simp [pow_two, Int.mul_emod, h]
  have h2 : p ^ k % 4 = 1 := by
    induction k with
    | zero => simp
    | succ n ih => rw [pow_succ, Int.mul_emod, ih, hp]; norm_num
  constructor <;> omega
