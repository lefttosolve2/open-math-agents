import OMAStatements.S_arxiv_1912_05710

open Matrix OMA.S_arxiv_1912_05710

private theorem cartan_normalize_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (z : ℚ) :
    normalized A z = A + (z + z⁻¹ - 2) • 1 := by
  unfold normalized OMA.S_arxiv_1912_05710.interior
  rw [sub_smul]
  abel

private theorem normalized_symm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (d : Fin n → ℚ) (hA : (A * diagonal d).IsSymm) (z : ℚ) :
    diagonal d * (normalized A z).transpose = normalized A z * diagonal d := by
  have h : diagonal d * A.transpose = A * diagonal d := by
    simpa only [Matrix.transpose_mul, Matrix.diagonal_transpose] using hA.eq
  simp only [cartan_normalize_eq, transpose_add, transpose_smul, transpose_one,
    Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.one_mul, Matrix.mul_one, h]

private theorem normalized_commute {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) (z : ℚ) :
    normalized A z * normalized B z = normalized B z * normalized A z ↔ A * B = B * A := by
  set S : Matrix (Fin n) (Fin n) ℚ := (z + z⁻¹ - 2) • 1
  have central (X : Matrix (Fin n) (Fin n) ℚ) : X * S = S * X := by
    simp [S]
  have identity :
      (A + S) * (B + S) - (B + S) * (A + S) = A * B - B * A := by
    simp only [Matrix.add_mul, Matrix.mul_add, central A, central B]
    abel
  rw [cartan_normalize_eq, cartan_normalize_eq]
  nth_rw 1 [← sub_eq_zero]
  rw [identity, sub_eq_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05710.main := by
  intro n A B d hd hA hB
  have cancel (X Y : Matrix (Fin n) (Fin n) ℚ) :
      X * diagonal d = Y * diagonal d ↔ X = Y := by
    constructor
    · intro h
      ext i j
      have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) h
      simp only [Matrix.mul_diagonal] at hij
      exact mul_right_cancel₀ (ne_of_gt (hd j)) hij
    · rintro rfl
      rfl
  have equivalence (z : ℚ) :
      normalized A z * diagonal d * (normalized B z).transpose =
      normalized B z * diagonal d * (normalized A z).transpose ↔ A * B = B * A := by
    rw [mul_assoc, mul_assoc, normalized_symm B d hB z, normalized_symm A d hA z,
      ← mul_assoc, ← mul_assoc, cancel, normalized_commute]
  exact and_congr (⟨fun h => (equivalence 1).mp (h 1 one_ne_zero),
    fun h z _ => (equivalence z).mpr h⟩) Iff.rfl
