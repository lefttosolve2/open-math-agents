import OMAStatements.S_mo_26250

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  have hs : a ^ 2 = (t * a * t⁻¹)⁻¹ * a := by simp [h, pow_two]
  refine ⟨hs, ?_⟩
  have hm := congrArg φ h
  simp only [map_mul, map_inv] at hm
  rw [mul_comm (φ t) (φ a), mul_assoc, mul_inv_cancel, mul_one] at hm
  calc
    φ (a ^ 2) = φ a * φ a := by rw [pow_two, map_mul]
    _ = (φ a)⁻¹ * φ a := congrArg (fun x => x * φ a) hm
    _ = 1 := inv_mul_cancel _
