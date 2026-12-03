import OMAStatements.S_mo_234749

open OMA.S_mo_234749

theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  have hexp : ∀ t : ℝ,
      ((1 - t) • A + t • C) * ((1 - t) • B + t • D) -
      ((1 - t) • B + t • D) * ((1 - t) • A + t • C) =
      ((1 - t) * t) • (A * D + C * B - (B * C + D * A)) := by
    intro t
    have hL : ((1 - t) • A + t • C) * ((1 - t) • B + t • D) =
        ((1 - t) * (1 - t)) • (A * B) + ((1 - t) * t) • (A * D + C * B) + (t * t) • (C * D) := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hR : ((1 - t) • B + t • D) * ((1 - t) • A + t • C) =
        ((1 - t) * (1 - t)) • (B * A) + ((1 - t) * t) • (B * C + D * A) + (t * t) • (D * C) := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hL, hR, hAB, hCD]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    have h2 := hexp (1 / 2 : ℝ)
    rw [h (1 / 2 : ℝ), sub_self] at h2
    ext i j
    have hij := congr_fun (congr_fun h2 i) j
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      smul_eq_mul] at hij
    simp only [Matrix.add_apply]
    linarith
  · intro h t
    have ht := hexp t
    rw [h, sub_self, smul_zero] at ht
    exact sub_eq_zero.mp ht
