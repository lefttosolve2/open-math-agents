import OMAStatements.S_mo_239685

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hcomm hreg hβ x y z
  apply hreg
  apply hreg
  have hmul : ∀ a b c : R, h * (h * β (β a b) c) = (a * b - b * a) * c - c * (a * b - b * a) := by
    intro a b c
    rw [hβ (β a b) c, mul_sub, ← mul_assoc, hβ a b, ← mul_assoc, hcomm c, mul_assoc, hβ a b]
  rw [mul_add, mul_add, mul_add, mul_add, hmul x y z, hmul y z x, hmul z x y]
  noncomm_ring
