import OMAStatements.S_mo_236606

open Matrix Polynomial OMA.S_mo_236606

theorem OMA.solution : type_of% @OMA.S_mo_236606.main := by
  intro m r Q a d₁ d₂ t hQ hQt _ _ hl
  dsimp only
  let Iom := (1 : Matrix (Index m r) (Index m r) ℝ)
  let U := fromRows (0 : Matrix (Fin m) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
  let D := fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
    (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ))
  let A := Q * diagonal a * Qᵀ
  let W := Qᵀ * U
  let l := fun i => t - d₁ - a i
  let L := diagonal l
  let R := diagonal (fun i => (l i)⁻¹)
  let δ := d₂-d₁
  have hD : D = d₁ • Iom + δ • (U * Uᵀ) := by
    have hu : U * Uᵀ = fromBlocks 0 0 0 (1 : Matrix (Fin r) (Fin r) ℝ) := by
      simp only [U, transpose_fromRows, fromRows_mul_fromCols, transpose_zero,
        transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul]
    rw [hu]
    ext (i | i) (j | j) <;> simp [D, Iom, δ, Matrix.one_apply] <;>
      split <;> simp_all <;> ring
  have hL : L = (t-d₁) • Iom - diagonal a := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [L, l, Iom]
    · simp [L, Iom, diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hLR : L * R = Iom := by
    dsimp only [L, R, Iom]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp [l, hl i]
  have hW : Wᵀ = Uᵀ * Q := by simp [W, transpose_mul]
  have hc : t • Iom - (A+D) = Q * (L - δ • (W * Wᵀ)) * Qᵀ := by
    rw [hD, hL, hW]
    simp only [W, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      Matrix.mul_one, Matrix.one_mul, Iom]
    have p : Q * ((Qᵀ * U) * (Uᵀ * Q)) * Qᵀ = U * Uᵀ := by
      calc
        _ = (Q * Qᵀ) * U * Uᵀ * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by simp [hQt]
    rw [p, hQt]
    rw [sub_smul]
    dsimp [A]
    module
  have hf : L - δ • (W * Wᵀ) = L * (1 - (δ • (R * W)) * Wᵀ) := by
    rw [mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLR, Matrix.one_mul]
  change (A+D).charpoly.eval t = (∏ i, l i) * det (1 - δ • (Wᵀ * R * W))
  rw [eval_charpoly]
  have hscalar : scalar (Index m r) t = t • Iom := by
    rw [show Iom = 1 from rfl, ← diagonal_one, ← diagonal_smul]
    simp [Matrix.scalar, Pi.smul_def, smul_eq_mul]
  rw [hscalar, hc]
  rw [det_mul_comm (_ * _) Qᵀ, ← Matrix.mul_assoc, hQ, Matrix.one_mul, hf,
    det_mul, det_one_sub_mul_comm, Matrix.mul_smul, ← Matrix.mul_assoc, det_diagonal]
