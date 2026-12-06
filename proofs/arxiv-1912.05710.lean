import OMAStatements.S_arxiv_1912_05710

open OMA.S_arxiv_1912_05710

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05710.main := by
  intro n A B d hd hAsym hBsym
  let D : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal d
  have hDA : D * A.transpose = A * D := by
    calc
      D * A.transpose = D.transpose * A.transpose := by rw [Matrix.diagonal_transpose]
      _ = (A * D).transpose := by rw [← Matrix.transpose_mul]
      _ = A * D := hAsym
  have hDB : D * B.transpose = B * D := by
    calc
      D * B.transpose = D.transpose * B.transpose := by rw [Matrix.diagonal_transpose]
      _ = (B * D).transpose := by rw [← Matrix.transpose_mul]
      _ = B * D := hBsym
  have hnorm (X : Matrix (Fin n) (Fin n) ℚ) (z : ℚ) :
      normalized X z = (z + z⁻¹ - 2) • (1 : Matrix (Fin n) (Fin n) ℚ) + X := by
    unfold OMA.S_arxiv_1912_05710.normalized OMA.S_arxiv_1912_05710.interior
    ext i j
    simp
    ring
  have hnorm_tr (X : Matrix (Fin n) (Fin n) ℚ) (z : ℚ) :
      (normalized X z).transpose =
        (z + z⁻¹ - 2) • (1 : Matrix (Fin n) (Fin n) ℚ) + X.transpose := by
    rw [hnorm X z, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  have hnorm_one (X : Matrix (Fin n) (Fin n) ℚ) : normalized X 1 = X := by
    rw [hnorm]
    norm_num
  have hexpand (X Y : Matrix (Fin n) (Fin n) ℚ) (hDY : D * Y.transpose = Y * D) (z : ℚ) :
      normalized X z * D * (normalized Y z).transpose =
        ((z + z⁻¹ - 2) * (z + z⁻¹ - 2)) • D +
          (z + z⁻¹ - 2) • (X * D) + (z + z⁻¹ - 2) • (Y * D) + (X * Y) * D := by
    rw [hnorm X z, hnorm_tr Y z]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
    rw [Matrix.mul_assoc X D Y.transpose, hDY, ← Matrix.mul_assoc X Y D]
    abel
  constructor
  · rintro ⟨hsym, hsupp⟩
    refine ⟨?_, hsupp⟩
    have h1 := hsym 1 one_ne_zero
    rw [hnorm_one A, hnorm_one B] at h1
    have hmul : A * B * D = B * A * D := by
      calc
        A * B * D = A * (B * D) := Matrix.mul_assoc A B D
        _ = A * (D * B.transpose) := by rw [hDB]
        _ = A * D * B.transpose := (Matrix.mul_assoc A D B.transpose).symm
        _ = B * D * A.transpose := h1
        _ = B * (D * A.transpose) := Matrix.mul_assoc B D A.transpose
        _ = B * (A * D) := by rw [hDA]
        _ = B * A * D := (Matrix.mul_assoc B A D).symm
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) hmul
    simp only [D, Matrix.mul_diagonal] at hij
    exact mul_right_cancel₀ (hd j).ne' hij
  · rintro ⟨hAB, hsupp⟩
    refine ⟨fun z _ => ?_, hsupp⟩
    rw [hexpand A B hDB z, hexpand B A hDA z, hAB]
    abel
