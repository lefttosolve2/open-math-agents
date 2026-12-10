import OMAStatements.S_mo_264106

open OMA.S_mo_264106

theorem OMA.solution : type_of% @OMA.S_mo_264106.main := by
  constructor
  · intro A _ a b c
    exact (mul_assoc a b c).symm
  · intro A _ h ⟨x, hx⟩ inj
    apply hx
    apply inj
    apply Subtype.ext
    ext b
    change x * b = 0 * b
    rw [h, h]
