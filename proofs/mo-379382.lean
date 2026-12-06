import OMAStatements.S_mo_379382

/-!
# Proof for MO 379382

For `a ≠ 0`, any common root `r` of `a * r^2 + b * r + c = 0` and `2 * a * r + b = 0`
satisfies `b^2 - 4 * a * c = (2 * a * r + b)^2 - 4 * a * (a * r^2 + b * r + c) = 0`.
Conversely, if `b^2 - 4 * a * c = 0`, then `r = -b / (2 * a)` solves both equations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    have hid : b ^ 2 - 4 * a * c =
        (2 * a * r + b) ^ 2 - 4 * a * (a * r ^ 2 + b * r + c) := by
      ring
    rw [hid, h1, h2]
    ring
  · intro hdisc
    refine ⟨-b / (2 * a), ?_, ?_⟩
    · field_simp [ha]
      linear_combination -hdisc
    · field_simp [ha]
      ring
