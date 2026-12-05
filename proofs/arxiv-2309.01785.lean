import OMAStatements.S_arxiv_2309_01785
import Mathlib

lemma OMA.aux {K R : Type*} [Field K] [Ring R] [Module K R] [IsScalarTower K R R]
    [SMulCommClass K R R] (A B Ai Bi : R) (p q c d : K)
    (hAAi : A * Ai = 1) (hBBi : B * Bi = 1)
    (hA : A ^ 2 + p • A + c • 1 = 0) (hB : B ^ 2 + q • B + d • 1 = 0) :
    Commute A (A * B + (c * d) • (Bi * Ai)) ∧ Commute B (A * B + (c * d) • (Bi * Ai)) := by
  have hA2 : A * A = -(p • A) - c • (1 : R) := by
    rw [← sub_eq_zero, ← hA, sq]; abel
  have hB2 : B * B = -(q • B) - d • (1 : R) := by
    rw [← sub_eq_zero, ← hB, sq]; abel
  have hAi : c • Ai = -A - p • (1 : R) := by
    have h1 : (A * A + p • A + c • (1 : R)) * Ai = 0 := by rw [← sq, hA, zero_mul]
    simp only [add_mul, mul_assoc, hAAi, mul_one, smul_mul_assoc, one_mul] at h1
    rw [← sub_eq_zero, ← h1]; abel
  have hBi : d • Bi = -B - q • (1 : R) := by
    have h1 : (B * B + q • B + d • (1 : R)) * Bi = 0 := by rw [← sq, hB, zero_mul]
    simp only [add_mul, mul_assoc, hBBi, mul_one, smul_mul_assoc, one_mul] at h1
    rw [← sub_eq_zero, ← h1]; abel
  have hz : A * B + (c * d) • (Bi * Ai) = A * B + (B + q • (1 : R)) * (A + p • (1 : R)) := by
    congr 1
    rw [mul_comm c d, ← smul_mul_smul_comm, hAi, hBi, ← neg_add', ← neg_add', neg_mul_neg]
  have k1 : A * (A * B) = -(p • (A * B)) - c • B := by
    rw [← mul_assoc, hA2]; simp [sub_mul, smul_mul_assoc]
  have k2 : B * (A * A) = -(p • (B * A)) - c • B := by
    rw [hA2]; simp [mul_sub, mul_smul_comm]
  have k3 : B * (B * A) = -(q • (B * A)) - d • A := by
    rw [← mul_assoc, hB2]; simp [sub_mul, smul_mul_assoc]
  have k4 : A * (B * B) = -(q • (A * B)) - d • A := by
    rw [hB2]; simp [mul_sub, mul_smul_comm]
  rw [hz]
  constructor
  · show A * (A * B + (B + q • (1 : R)) * (A + p • (1 : R))) =
      (A * B + (B + q • (1 : R)) * (A + p • (1 : R))) * A
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, mul_assoc,
      smul_add]
    rw [k1, k2]; abel
  · show B * (A * B + (B + q • (1 : R)) * (A + p • (1 : R))) =
      (A * B + (B + q • (1 : R)) * (A + p • (1 : R))) * B
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, mul_assoc,
      smul_add]
    rw [k3, k4]; abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d hcd hA hB u z
  exact OMA.aux (a : Module.End K V) (b : Module.End K V) (↑a⁻¹ : Module.End K V)
    (↑b⁻¹ : Module.End K V) p q c d (Units.mul_inv a) (Units.mul_inv b) hA hB
