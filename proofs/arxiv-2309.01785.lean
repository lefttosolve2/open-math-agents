import OMAStatements.S_arxiv_2309_01785

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d _ ha hb
  dsimp only
  set A : Module.End K V := (a : Module.End K V) with hAdef
  set B : Module.End K V := (b : Module.End K V) with hBdef
  have hAAi : A * ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V) = 1 := a.mul_inv
  have hBBi : B * ((b⁻¹ : (Module.End K V)ˣ) : Module.End K V) = 1 := b.mul_inv
  have hcA : c • ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V) = -(A + p • 1) := by
    have h0 := congrArg (· * ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V)) ha
    simp only [add_mul, sq, mul_assoc, hAAi, mul_one, smul_mul_assoc, one_mul, zero_mul] at h0
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h0
  have hdB : d • ((b⁻¹ : (Module.End K V)ˣ) : Module.End K V) = -(B + q • 1) := by
    have h0 := congrArg (· * ((b⁻¹ : (Module.End K V)ˣ) : Module.End K V)) hb
    simp only [add_mul, sq, mul_assoc, hBBi, mul_one, smul_mul_assoc, one_mul, zero_mul] at h0
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h0
  have hz : ((a * b : (Module.End K V)ˣ) : Module.End K V) +
      (c * d) • ((((a * b)⁻¹ : (Module.End K V)ˣ)) : Module.End K V) =
      A * B + (B + q • 1) * (A + p • 1) := by
    have e : (d • ((b⁻¹ : (Module.End K V)ˣ) : Module.End K V)) *
        (c • ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V)) =
        (c * d) • (((b⁻¹ : (Module.End K V)ˣ) : Module.End K V) *
          ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V)) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm d c]
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, ← e, hcA, hdB, neg_mul_neg]
  rw [hz]
  have hXa : A ^ 2 + p • A = -(c • (1 : Module.End K V)) := by
    rw [eq_neg_iff_add_eq_zero]; exact ha
  have hXb : B ^ 2 + q • B = -(d • (1 : Module.End K V)) := by
    rw [eq_neg_iff_add_eq_zero]; exact hb
  constructor
  · show A * (A * B + (B + q • 1) * (A + p • 1)) = (A * B + (B + q • 1) * (A + p • 1)) * A
    rw [← sub_eq_zero]
    have : A * (A * B + (B + q • 1) * (A + p • 1)) - (A * B + (B + q • 1) * (A + p • 1)) * A =
        (A ^ 2 + p • A) * B - B * (A ^ 2 + p • A) := by
      simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_add, sq, smul_smul]
      abel
    rw [this, hXa]
    simp [smul_mul_assoc, mul_smul_comm]
  · show B * (A * B + (B + q • 1) * (A + p • 1)) = (A * B + (B + q • 1) * (A + p • 1)) * B
    rw [← sub_eq_zero]
    have : B * (A * B + (B + q • 1) * (A + p • 1)) - (A * B + (B + q • 1) * (A + p • 1)) * B =
        (B ^ 2 + q • B) * A - A * (B ^ 2 + q • B) := by
      simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_add, sq, smul_smul]
      abel
    rw [this, hXb]
    simp [smul_mul_assoc, mul_smul_comm]
