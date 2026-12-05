import OMAStatements.S_arxiv_2309_01785

namespace OMA.P_arxiv_2309_01785

open OMA.S_arxiv_2309_01785

theorem solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d _ ha hb
  dsimp only
  set A : Module.End K V := (a : Module.End K V)
  set B : Module.End K V := (b : Module.End K V)
  set Ai : Module.End K V := (↑a⁻¹ : Module.End K V)
  set Bi : Module.End K V := (↑b⁻¹ : Module.End K V)
  have hAAi : A * Ai = 1 := a.mul_inv
  have hAiA : Ai * A = 1 := a.inv_mul
  have hBBi : B * Bi = 1 := b.mul_inv
  have hBiB : Bi * B = 1 := b.inv_mul
  have hcAi : c • Ai = -(A + p • 1) := by
    have h1 := congrArg (fun x => x * Ai) ha
    simp only [add_mul, smul_mul_assoc, one_mul, zero_mul, sq, mul_assoc, hAAi, mul_one] at h1
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa [add_assoc] using h1
  have hdBi : d • Bi = -(B + q • 1) := by
    have h1 := congrArg (fun x => x * Bi) hb
    simp only [add_mul, smul_mul_assoc, one_mul, zero_mul, sq, mul_assoc, hBBi, mul_one] at h1
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa [add_assoc] using h1
  have hinv_u : (↑(a * b)⁻¹ : Module.End K V) = Bi * Ai := by
    rw [mul_inv_rev, Units.val_mul]
  have hz : (↑(a * b) : Module.End K V) + (c * d) • (↑(a * b)⁻¹ : Module.End K V) =
      A * B + B * A + p • B + q • A + (p * q) • 1 := by
    rw [Units.val_mul, hinv_u]
    have hcd : (c * d) • (Bi * Ai) = (d • Bi) * (c • Ai) := by
      rw [smul_mul_smul_comm, mul_comm d c]
    rw [hcd, hdBi, hcAi, neg_mul_neg]
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
    change A * B + _ = _
    abel
  have hA2 : A * A = -p • A - c • 1 := by
    have h1 : A * A + p • A + c • 1 = 0 := by simpa [sq] using ha
    rw [eq_sub_iff_add_eq, neg_smul, eq_neg_iff_add_eq_zero]
    rw [← h1]
    abel
  have hB2 : B * B = -q • B - d • 1 := by
    have h1 : B * B + q • B + d • 1 = 0 := by simpa [sq] using hb
    rw [eq_sub_iff_add_eq, neg_smul, eq_neg_iff_add_eq_zero]
    rw [← h1]
    abel
  constructor
  · change A * _ = _ * A
    rw [hz]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [← mul_assoc A A B, mul_assoc B A A, hA2]
    simp only [sub_mul, mul_sub, neg_smul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_assoc]
    abel
  · change B * _ = _ * B
    rw [hz]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [← mul_assoc B B A, mul_assoc A B B, hB2]
    simp only [sub_mul, mul_sub, neg_smul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_assoc]
    abel

end OMA.P_arxiv_2309_01785

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main :=
  OMA.P_arxiv_2309_01785.solution
