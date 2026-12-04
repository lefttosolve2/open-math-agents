import OMAStatements.S_mo_319130
open OMA.S_mo_319130

theorem OMA.solution : type_of% @OMA.S_mo_319130.main := by
  intro q a b hq
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  constructor
  · intro p r h
    apply Prod.ext
    · apply mul_left_cancel₀ hq
      have hh := congrArg Prod.fst h
      dsimp [scaledShift] at hh
      omega
    · apply mul_left_cancel₀ hq
      have hh := congrArg Prod.snd h
      dsimp [scaledShift] at hh
      omega
  · intro p L U hL hU
    have hid : (q : ℝ)^2 * (((p.1 : ℝ) - (a : ℝ) / q)^2 + ((p.2 : ℝ) - (b : ℝ) / q)^2) =
        ((scaledShift q a b p).1 : ℝ)^2 + ((scaledShift q a b p).2 : ℝ)^2 := by
      dsimp [scaledShift]
      push_cast
      field_simp
      <;> ring
    constructor
    · rw [← hid]
      exact mul_le_mul_of_nonneg_left hL (sq_nonneg _)
    · rw [← hid]
      exact mul_le_mul_of_nonneg_left hU (sq_nonneg _)