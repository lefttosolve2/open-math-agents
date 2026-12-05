import OMAStatements.S_mo_273641

namespace OMA.P_mo_273641

private lemma sq_eq_smul_one_of_trace_zero (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.trace = 0) :
    ∃ s : ℂ, A ^ 2 = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h11 : A 1 1 = -A 0 0 := by
    have ht : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hA
    exact eq_neg_of_add_eq_zero_right ht
  refine ⟨A 0 0 ^ 2 + A 0 1 * A 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, h11] <;> ring

private lemma anticomm_of_relation (x y : Matrix (Fin 2) (Fin 2) ℂ)
    (hrel : x ^ 2 + y ^ 2 = 1 + (x * y - y * x) ^ 2) :
    x * (-Complex.I • (x * y - y * x)) + (-Complex.I • (x * y - y * x)) * x = 0 := by
  let x0 : ℂ := (2 : ℂ)⁻¹ * x.trace
  let y0 : ℂ := (2 : ℂ)⁻¹ * y.trace
  let tx : Matrix (Fin 2) (Fin 2) ℂ := x - x0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let ty : Matrix (Fin 2) (Fin 2) ℂ := y - y0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have htx_tr : tx.trace = 0 := by
    simp only [tx, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, x0]
    ring
  have hty_tr : ty.trace = 0 := by
    simp only [ty, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, y0]
    ring
  have hc_tr : (x * y - y * x).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm x y, sub_self]
  obtain ⟨sx, htx_sq⟩ := sq_eq_smul_one_of_trace_zero tx htx_tr
  obtain ⟨sy, hty_sq⟩ := sq_eq_smul_one_of_trace_zero ty hty_tr
  obtain ⟨sc, hc_sq⟩ := sq_eq_smul_one_of_trace_zero (x * y - y * x) hc_tr
  have hx_eq : x = x0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + tx := by simp [tx]
  have hy_eq : y = y0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ty := by simp [ty]
  have hx_sq : x ^ 2 = (x0 ^ 2 + sx) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * x0) • tx := by
    calc
      x ^ 2 = (x0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + tx) *
          (x0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + tx) := by rw [pow_two, hx_eq]
      _ = (x0 ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * x0) • tx + tx ^ 2 := by
          simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
            smul_smul, pow_two]
          rw [two_mul, add_smul]
          abel
      _ = (x0 ^ 2 + sx) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * x0) • tx := by
          rw [htx_sq, add_smul]
          abel
  have hy_sq : y ^ 2 = (y0 ^ 2 + sy) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * y0) • ty := by
    calc
      y ^ 2 = (y0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ty) *
          (y0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ty) := by rw [pow_two, hy_eq]
      _ = (y0 ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * y0) • ty + ty ^ 2 := by
          simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
            smul_smul, pow_two]
          rw [two_mul, add_smul]
          abel
      _ = (y0 ^ 2 + sy) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * y0) • ty := by
          rw [hty_sq, add_smul]
          abel
  have hlin : (2 * x0) • tx + (2 * y0) • ty =
      (1 + sc - (x0 ^ 2 + y0 ^ 2 + sx + sy)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h0 := hrel
    rw [hx_sq, hy_sq, hc_sq] at h0
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) + sc • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (1 + sc) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [add_smul, one_smul]
    rw [h1] at h0
    have h2 : ((x0 ^ 2 + sx) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * x0) • tx) +
        ((y0 ^ 2 + sy) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * y0) • ty) =
        (x0 ^ 2 + y0 ^ 2 + sx + sy) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((2 * x0) • tx + (2 * y0) • ty) := by
      simp only [add_smul]
      abel
    rw [h2] at h0
    rw [sub_smul]
    exact eq_sub_of_add_eq' h0
  have htr := congrArg Matrix.trace hlin
  simp only [Matrix.trace_add, Matrix.trace_smul, htx_tr, hty_tr, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_zero, add_zero] at htr
  have hscalar : 1 + sc - (x0 ^ 2 + y0 ^ 2 + sx + sy) = 0 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp htr.symm).resolve_right h2
  rw [hscalar, zero_smul] at hlin
  have hcomb : x0 • tx = -(y0 • ty) := by
    have hhalf := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (2 : ℂ)⁻¹ • M) hlin
    simp only [smul_add, smul_smul, smul_zero] at hhalf
    have h2 : (2 : ℂ)⁻¹ * (2 * x0) = x0 := by ring
    have h2' : (2 : ℂ)⁻¹ * (2 * y0) = y0 := by ring
    rw [h2, h2'] at hhalf
    exact eq_neg_of_add_eq_zero_left hhalf
  have hcomm_eq : x * y - y * x = tx * ty - ty * tx := by
    rw [hx_eq, hy_eq]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
    rw [mul_comm x0 y0]
    abel
  have htx_anti : tx * (tx * ty - ty * tx) + (tx * ty - ty * tx) * tx = 0 := by
    calc
      tx * (tx * ty - ty * tx) + (tx * ty - ty * tx) * tx
        = (tx ^ 2) * ty - ty * (tx ^ 2) := by
          simp only [pow_two, mul_sub, sub_mul, mul_assoc]
          abel
      _ = (sx • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ty - ty * (sx • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [htx_sq]
      _ = 0 := by simp
  have hx0_comm : (2 * x0) • (tx * ty - ty * tx) = 0 := by
    have h1 : x0 • (tx * ty - ty * tx) = (x0 • tx) * ty - ty * (x0 • tx) := by
      simp [smul_sub]
    have h2 : (-(y0 • ty)) * ty - ty * (-(y0 • ty)) = 0 := by
      simp
    rw [hcomb] at h1
    rw [h2] at h1
    rw [mul_smul, h1, smul_zero]
  have hmain : x * (x * y - y * x) + (x * y - y * x) * x = 0 := by
    rw [hcomm_eq, hx_eq]
    calc
      (x0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + tx) * (tx * ty - ty * tx) +
          (tx * ty - ty * tx) * (x0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + tx)
        = (2 * x0) • (tx * ty - ty * tx) +
            (tx * (tx * ty - ty * tx) + (tx * ty - ty * tx) * tx) := by
          simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
          rw [two_mul, add_smul]
          abel
      _ = 0 := by rw [hx0_comm, htx_anti, add_zero]
  calc
    x * (-Complex.I • (x * y - y * x)) + (-Complex.I • (x * y - y * x)) * x
      = (-Complex.I) • (x * (x * y - y * x) + (x * y - y * x) * x) := by
        simp [smul_add]
    _ = 0 := by rw [hmain, smul_zero]

end OMA.P_mo_273641

/-- Proof of MathOverflow 273641: for any complex `2 × 2` matrices satisfying
`x^2 + y^2 = 1 + (xy - yx)^2`, the commutator `xy - yx` (and hence `-i[x, y]`)
anticommutes with both `x` and `y`. -/
theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ hrel
  refine ⟨OMA.P_mo_273641.anticomm_of_relation x y hrel, ?_⟩
  have hrel' : y ^ 2 + x ^ 2 = 1 + (y * x - x * y) ^ 2 := by
    have hsq : (y * x - x * y) ^ 2 = (x * y - y * x) ^ 2 := by
      have : y * x - x * y = -(x * y - y * x) := by abel
      rw [this, neg_sq]
    rw [hsq, add_comm (y ^ 2) (x ^ 2)]
    exact hrel
  have hy := OMA.P_mo_273641.anticomm_of_relation y x hrel'
  have heq : x * y - y * x = -(y * x - x * y) := by abel
  rw [heq, smul_neg, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, hy, neg_zero]
