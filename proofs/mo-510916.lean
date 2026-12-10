import OMAStatements.S_mo_510916

theorem OMA.solution : type_of% @OMA.S_mo_510916.main := by
  rintro X S _ _ _ r τ h c s x y ⟨p, q, hp, _⟩ ⟨a, b, _, hb⟩
  exact ⟨p * τ (r (x,y)).1, τ (r (x,y)).2 * b, by rw [← mul_assoc, hp], by rw [← mul_assoc, mul_assoc s, ← h, ← mul_assoc, hb]⟩
