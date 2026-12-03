import OMAStatements.S_arxiv_2309_01785
import Mathlib

/-!
The quadratic relations give `c a⁻¹ = -a - p` and `d b⁻¹ = -b - q`, so the element is
`z = a b + (b + q) (a + p) = a b + b a + p b + q a + p q`. Commutation with `a` then reduces to
`a² b - b a² = -p (a b - b a)`, which follows from `a² = -c - p a`, and similarly for `b`.
-/

private lemma comm_aux {K E : Type} [Field K] [Ring E] [Algebra K E] (A A' B B' : E)
    (p q c d : K) (hAA' : A * A' = 1) (hBB' : B * B' = 1)
    (ha : A ^ 2 + p • A + c • (1 : E) = 0) (hb : B ^ 2 + q • B + d • (1 : E) = 0) :
    A * (A * B + (c * d) • (B' * A')) = (A * B + (c * d) • (B' * A')) * A ∧
      B * (A * B + (c * d) • (B' * A')) = (A * B + (c * d) • (B' * A')) * B := by
  have hAA : A * A = -(c • (1 : E)) - p • A := by
    rw [← pow_two]
    exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left ha)
  have hBB : B * B = -(d • (1 : E)) - q • B := by
    rw [← pow_two]
    exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left hb)
  have hcA : c • A' = -A - p • (1 : E) := by
    have h0 : A * A * A' = A := by rw [mul_assoc, hAA', mul_one]
    rw [hAA, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hAA'] at h0
    rw [← h0]
    module
  have hdB : d • B' = -B - q • (1 : E) := by
    have h0 : B * B * B' = B := by rw [mul_assoc, hBB', mul_one]
    rw [hBB, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hBB'] at h0
    rw [← h0]
    module
  have hz : A * B + (c * d) • (B' * A') =
      A * B + B * A + p • B + q • A + (p * q) • (1 : E) := by
    have e1 : (c * d) • (B' * A') = (d • B') * (c • A') := by
      rw [smul_mul_smul_comm, mul_comm d c]
    rw [e1, hdB, hcA]
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
    module
  have h1 : A * A * B = -(c • B) - p • (A * B) := by
    rw [hAA, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have h2 : B * A * A = -(c • B) - p • (B * A) := by
    rw [mul_assoc, hAA, mul_sub, mul_neg, mul_smul_comm, mul_smul_comm, mul_one]
  have h3 : B * B * A = -(d • A) - q • (B * A) := by
    rw [hBB, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have h4 : A * B * B = -(d • A) - q • (A * B) := by
    rw [mul_assoc, hBB, mul_sub, mul_neg, mul_smul_comm, mul_smul_comm, mul_one]
  have L1 : A * (A * B + B * A + p • B + q • A + (p * q) • (1 : E)) =
      A * A * B + A * B * A + p • (A * B) + q • (A * A) + (p * q) • A := by
    rw [mul_add, mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, mul_one]
  have R1 : (A * B + B * A + p • B + q • A + (p * q) • (1 : E)) * A =
      A * B * A + B * A * A + p • (B * A) + q • (A * A) + (p * q) • A := by
    rw [add_mul, add_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      one_mul]
  have L2 : B * (A * B + B * A + p • B + q • A + (p * q) • (1 : E)) =
      B * A * B + B * B * A + p • (B * B) + q • (B * A) + (p * q) • B := by
    rw [mul_add, mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, mul_one]
  have R2 : (A * B + B * A + p • B + q • A + (p * q) • (1 : E)) * B =
      A * B * B + B * A * B + p • (B * B) + q • (A * B) + (p * q) • B := by
    rw [add_mul, add_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      one_mul]
  rw [hz]
  constructor
  · rw [L1, R1, h1, h2]
    module
  · rw [L2, R2, h3, h4]
    module

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d _ ha hb
  exact comm_aux (a : Module.End K V) (↑a⁻¹ : Module.End K V) (b : Module.End K V)
    (↑b⁻¹ : Module.End K V) p q c d (Units.mul_inv a) (Units.mul_inv b) ha hb
