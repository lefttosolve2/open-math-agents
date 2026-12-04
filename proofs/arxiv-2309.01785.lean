import OMAStatements.S_arxiv_2309_01785

-- Proof against a statement another account has sent (pull request 139352); not merged yet.
-- a^-1 = -(1/c)(a + p), b^-1 = -(1/d)(b + q), so z = ab + (b + q)(a + p); then
-- a z - z a = (a^2 + p a + c) b - b (a^2 + p a + c) = 0, and symmetrically for b.

theorem OMA.inv_formula_230901785 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (a : (Module.End K V)ˣ) (p c : K) (hc : c ≠ 0)
    (ha : (a : Module.End K V) ^ 2 + p • (a : Module.End K V) + c • 1 = 0) :
    ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V) = -(c⁻¹) • ((a : Module.End K V) + p • 1) := by
  have h1 : ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V) * (a : Module.End K V) = 1 := a.inv_mul
  have h2 : ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V) *
      ((a : Module.End K V) ^ 2 + p • (a : Module.End K V) + c • 1) = 0 := by rw [ha, mul_zero]
  rw [mul_add, mul_add, sq, ← mul_assoc, h1, one_mul, mul_smul_comm, h1, mul_smul_comm,
    mul_one] at h2
  have h3 : c • ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V) =
      -((a : Module.End K V) + p • 1) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
  calc ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V)
      = c⁻¹ • (c • ((a⁻¹ : (Module.End K V)ˣ) : Module.End K V)) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = -(c⁻¹) • ((a : Module.End K V) + p • 1) := by rw [h3, smul_neg, neg_smul]

theorem OMA.comm_230901785 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A B : Module.End K V) (p q c : K) (hA : A * A = -(p • A) - c • 1) :
    A * (A * B + B * A + p • B + q • A + (p * q) • 1) =
      (A * B + B * A + p • B + q • A + (p * q) • 1) * A := by
  have hAA : ∀ X : Module.End K V, A * (A * X) = -(p • (A * X)) - c • X := by
    intro X; rw [← mul_assoc, hA, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hBAA : B * (A * A) = -(p • (B * A)) - c • B := by
    rw [hA, mul_sub, mul_neg, mul_smul_comm, mul_smul_comm, mul_one]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc]
  rw [hAA B, hBAA]
  module

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d hcd ha hb
  have hc : c ≠ 0 := left_ne_zero_of_mul hcd
  have hd : d ≠ 0 := right_ne_zero_of_mul hcd
  simp only
  set A : Module.End K V := (a : Module.End K V) with hAdef
  set B : Module.End K V := (b : Module.End K V) with hBdef
  have hainv := OMA.inv_formula_230901785 a p c hc ha
  have hbinv := OMA.inv_formula_230901785 b q d hd hb
  have hz : ((a * b : (Module.End K V)ˣ) : Module.End K V) +
      (c * d) • (((a * b)⁻¹ : (Module.End K V)ˣ) : Module.End K V) =
      A * B + B * A + p • B + q • A + (p * q) • 1 := by
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, hainv, hbinv, ← hAdef, ← hBdef]
    rw [smul_mul_smul_comm, smul_smul]
    have : c * d * (-d⁻¹ * -c⁻¹) = 1 := by field_simp
    rw [this, one_smul]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_smul]
    module
  have hA2 : A * A = -(p • A) - c • 1 := by
    have : A ^ 2 + p • A + c • 1 = 0 := ha
    rw [sq] at this
    calc A * A = (A * A + p • A + c • 1) - p • A - c • 1 := by abel
      _ = -(p • A) - c • 1 := by rw [this]; abel
  have hB2 : B * B = -(q • B) - d • 1 := by
    have : B ^ 2 + q • B + d • 1 = 0 := hb
    rw [sq] at this
    calc B * B = (B * B + q • B + d • 1) - q • B - d • 1 := by abel
      _ = -(q • B) - d • 1 := by rw [this]; abel
  rw [hz]
  constructor
  · exact OMA.comm_230901785 A B p q c hA2
  · have h := OMA.comm_230901785 B A q p d hB2
    have e : A * B + B * A + p • B + q • A + (p * q) • 1 =
        B * A + A * B + q • A + p • B + (q * p) • 1 := by
      rw [mul_comm p q]; abel
    rw [e]
    exact h
