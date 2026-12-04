import OMAStatements.S_mo_255268

open Real MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have hIntegral : (∫ t in (0 : ℝ)..(2 * π), cos t ^ 4) = 3 * π / 4 := by
    rw [integral_cos_pow (a := 0) (b := 2 * π) 2, integral_cos_sq]
    norm_num [sin_two_pi, sin_zero]
    ring
  refine ⟨hIntegral, ?_⟩
  intro C hC
  rw [hIntegral] at hC
  have hPos : 0 < 3 * π / 4 := by positivity
  apply le_of_mul_le_mul_right _ hPos
  calc
    (8 / 3 : ℝ) * (3 * π / 4) = 2 * π := by ring
    _ ≤ C ^ 4 * (3 * π / 4) := hC
