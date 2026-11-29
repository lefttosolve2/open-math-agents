import OMAStatements.S_mse_807649

theorem OMA.solution : type_of% @OMA.S_mse_807649.main := by
  refine ⟨?_, by decide, by decide⟩
  rintro x y u v hx hy ⟨a,ha⟩ ⟨b,hb⟩ h
  rw [ha,hb,pow_add,pow_add] at h ⊢
  have hxy : y^b < x^a := by
    by_contra! hle
    exact (not_lt_of_ge (Nat.mul_le_mul hle hle)) h
  have hpos : 0 < y^b := by positivity
  have hle : y^b+1 ≤ x^a := by omega
  have hm := Nat.mul_le_mul hle hle
  nlinarith