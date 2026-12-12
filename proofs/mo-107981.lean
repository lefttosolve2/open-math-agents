-- Credit: @longvvy
import OMAStatements.S_mo_107981

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s h1 h2 d lo hi
  have hd : d ^ 2 = 1 - 4 * p * q * s ^ 2 := Real.sq_sqrt h2
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hq : q ≠ 0 := by rintro rfl; simp at h1
  have hs : s ≠ 0 := by rintro rfl; simp at h1
  have hpos : 0 < 2 * q * s := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show (1 - d) / (2 * q * s) = p * s + q * s * ((1 - d) / (2 * q * s)) ^ 2
    field_simp
    nlinarith [hd]
  · show (1 + d) / (2 * q * s) = p * s + q * s * ((1 + d) / (2 * q * s)) ^ 2
    field_simp
    nlinarith [hd]
  · show (1 - d) / (2 * q * s) ≤ (1 + d) / (2 * q * s)
    gcongr
    linarith
