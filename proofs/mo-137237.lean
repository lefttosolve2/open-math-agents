import OMAStatements.S_mo_137237
import Mathlib

/-!
The statement fails for `a = 1`. The vector `(1, √3)` has norm `2`, so its image is the point
`q = (cosh 2, sinh 2 / 2, sinh 2 * √3 / 2)`, which lies in the left-hand set. If it were in the
right-hand set, the two distances would agree. The first is `arcosh (cosh 2)` and the second is
`arcosh (cosh 2 ^ 2 - sinh 2 ^ 2 / 2) = arcosh (1 + sinh 2 ^ 2 / 2)`. Applying `cosh` gives
`cosh 2 = 1 + sinh 2 ^ 2 / 2`, that is `(cosh 2 - 1) ^ 2 = 0`, which contradicts `1 < cosh 2`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137237.main) := by
  intro h
  have key : ∀ x y : ℝ, x = Real.cosh 2 → y = 1 + Real.sinh 2 ^ 2 / 2 →
      Real.arcosh x = Real.arcosh y → False := by
    rintro x y rfl rfl hxy
    have hc := congrArg Real.cosh hxy
    rw [Real.cosh_arcosh (Real.one_le_cosh 2),
      Real.cosh_arcosh (by nlinarith [sq_nonneg (Real.sinh 2)])] at hc
    have hlt : 1 < Real.cosh 2 := Real.one_lt_cosh.2 (by norm_num)
    nlinarith [Real.cosh_sq 2, mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr1 : Real.sqrt ((1 : ℝ) ^ 2 + Real.sqrt 3 ^ 2) = 2 := by
    rw [h3, show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hr2 : Real.sqrt ((2 * 1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 2 := by
    rw [show (2 * 1 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hmem : OMA.S_mo_137237.expAtOrigin (1, Real.sqrt 3) ∈
      OMA.S_mo_137237.expAtOrigin '' {v : ℝ × ℝ | v.1 = 1} := ⟨(1, Real.sqrt 3), rfl, rfl⟩
  rw [h 1 one_pos] at hmem
  obtain ⟨-, -, hd⟩ := hmem
  simp only [OMA.S_mo_137237.hyperbolicDist, OMA.S_mo_137237.expAtOrigin, hr1, hr2] at hd
  exact key _ _ (by ring) (by linear_combination Real.cosh_sq 2) hd
