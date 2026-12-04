import OMAStatements.S_arxiv_2309_01785
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d hcd ha hb
  dsimp only
  have hc : c ≠ 0 := left_ne_zero_of_mul hcd
  have hd : d ≠ 0 := right_ne_zero_of_mul hcd
  have hAi : (a : Module.End K V) * (↑a⁻¹ : Module.End K V) = 1 := Units.mul_inv a
  have hBi : (b : Module.End K V) * (↑b⁻¹ : Module.End K V) = 1 := Units.mul_inv b
  have hca : c • (↑a⁻¹ : Module.End K V) = -((a : Module.End K V) + p • 1) := by
    have h := congrArg (· * (↑a⁻¹ : Module.End K V)) ha
    simp only [add_mul, zero_mul, smul_mul_assoc, one_mul, pow_two, mul_assoc, hAi,
      mul_one] at h
    rw [eq_neg_iff_add_eq_zero, ← h]
    abel
  have hdb : d • (↑b⁻¹ : Module.End K V) = -((b : Module.End K V) + q • 1) := by
    have h := congrArg (· * (↑b⁻¹ : Module.End K V)) hb
    simp only [add_mul, zero_mul, smul_mul_assoc, one_mul, pow_two, mul_assoc, hBi,
      mul_one] at h
    rw [eq_neg_iff_add_eq_zero, ← h]
    abel
  have hz : ((a * b : (Module.End K V)ˣ) : Module.End K V) +
      (c * d) • (↑(a * b)⁻¹ : Module.End K V) =
      (a : Module.End K V) * b + ((b : Module.End K V) + q • 1) * ((a : Module.End K V) + p • 1) := by
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, mul_comm c d, ← smul_mul_smul_comm, hca, hdb,
      neg_mul_neg]
  rw [hz]
  set A : Module.End K V := a.val
  set B : Module.End K V := b.val
  constructor
  · rw [Commute, SemiconjBy, ← sub_eq_zero]
    have e : A * (A * B + (B + q • 1) * (A + p • 1)) - (A * B + (B + q • 1) * (A + p • 1)) * A =
        (A ^ 2 + p • A + c • 1) * B - B * (A ^ 2 + p • A + c • 1) := by
      simp only [pow_two, mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        mul_one, one_mul, mul_assoc, smul_add, smul_sub, smul_smul, mul_comm q p]
      abel
    rw [e, ha, zero_mul, mul_zero, sub_zero]
  · rw [Commute, SemiconjBy, ← sub_eq_zero]
    have e : B * (A * B + (B + q • 1) * (A + p • 1)) - (A * B + (B + q • 1) * (A + p • 1)) * B =
        (B ^ 2 + q • B + d • 1) * A - A * (B ^ 2 + q • B + d • 1) := by
      simp only [pow_two, mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        mul_one, one_mul, mul_assoc, smul_add, smul_sub, smul_smul, mul_comm q p]
      abel
    rw [e, hb, zero_mul, mul_zero, sub_zero]
