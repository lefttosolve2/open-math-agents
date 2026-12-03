import OMAStatements.S_mo_310979

/-!
# Lyapunov complementarity and the stable-matrix parametrization

MathOverflow 310979, asked by Ludwig. The first step specializes the
semidefinite Lyapunov complementarity theorem of M. S. Gowda and Y. Song
(SIAM J. Matrix Anal. Appl. 24 (2002), Theorem 9, p. 32,
doi:10.1137/S0895479800377927) to B = -A and Q = B + Bᵀ. The second step is
a real spectral theorem for a pair of complementary quadratic forms. It
does not involve the original matrix or any skew term.
-/

namespace OMA.R_mo_310979_R1
open Matrix OMA.S_mo_310979

/-- The Lyapunov complementarity certificate in the original coordinates.
The inverse metric H is included so that positive definiteness and the
orientation of the inverse used in the reconstruction are explicit. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∃ (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), IsUnit P ∧
      (∀ i, d i < 0) ∧ A = P * Matrix.diagonal d * P⁻¹) →
    ∃ (X Y H : Matrix (Fin n) (Fin n) ℝ),
      X.transpose = X ∧ Y.transpose = Y ∧ H.transpose = H ∧
      (∀ v : Fin n → ℝ, 0 ≤ dotProduct v (Y.mulVec v)) ∧
      (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)) ∧
      Y * X = 0 ∧ (1 + X) * H = 1 ∧
      A * (1 + X) + (1 + X) * A.transpose = -Y

/-- In an orthonormal basis adapted to the positive range of Y, the metric
H is the identity on that range. The positive trace makes this range
nonempty. The two negative arrays are recorded using the source's blocks. -/
def H2 : Prop :=
  ∀ (n : ℕ) (Y H : Matrix (Fin n) (Fin n) ℝ),
    Y.transpose = Y → H.transpose = H →
    (∀ v : Fin n → ℝ, 0 ≤ dotProduct v (Y.mulVec v)) →
    (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)) →
    Y * H = Y → 0 < Y.trace →
    ∃ (r : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ),
      1 ≤ r ∧ r ≤ n ∧ T.transpose * T = 1 ∧ T * T.transpose = 1 ∧
      (∀ i, e i < 0) ∧
      T * blk1 n r e * T.transpose = (-(1/2 : ℝ)) • Y ∧
      T * blk2 n r e * T.transpose = -H

private theorem skew_trace {n : ℕ} (K H : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.transpose = -K) (hH : H.transpose = H) : (K * H).trace = 0 := by
  have hc : (K * H).trace = -(K * H).trace := by
    calc
      (K * H).trace = (K * H).transpose.trace := (Matrix.trace_transpose _).symm
      _ = (H * (-K)).trace := by rw [Matrix.transpose_mul, hH, hK]
      _ = -(K * H).trace := by rw [mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_310979.main := by
  intro cert spectral n A hA htrace
  obtain ⟨X,Y,H,hX,hY,hH,hYpos,hHpos,hYX,hRH,hL⟩ := cert n A hA
  have hYR : Y * (1 + X) = Y := by simp [mul_add, hYX]
  have hYH : Y * H = Y := by
    calc
      Y * H = (Y * (1 + X)) * H := congrArg (fun Z => Z * H) hYR.symm
      _ = Y := by rw [mul_assoc, hRH, mul_one]
  let K := A * (1 + X) + (1/2 : ℝ) • Y
  have hK : K.transpose = -K := by
    simp only [K, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, hX,
      Matrix.transpose_smul, hY]
    ext i j
    have h := congrArg (fun Z : Matrix (Fin n) (Fin n) ℝ => Z i j) hL
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at *
    linarith
  have ha : A = (-(1/2 : ℝ)) • Y + K * H := by
    simp only [K, add_mul, mul_assoc, hRH, mul_one, smul_mul_assoc, hYH]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have ht : 0 < Y.trace := by
    rw [ha, Matrix.trace_add, Matrix.trace_smul, skew_trace K H hK hH] at htrace
    simp only [smul_eq_mul] at htrace
    linarith
  obtain ⟨r,T,e,hr,hrn,hTT,hTT',he,hD,hB⟩ := spectral n Y H hY hH hYpos hHpos hYH ht
  let S := -(T.transpose * K * T)
  have hS : S.transpose = -S := by
    simp only [S, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
      hK, mul_neg, neg_mul, neg_neg, mul_assoc]
  refine ⟨r,T,S,e,hr,hrn,hTT,hS,he,?_⟩
  have hTS : T * S = (-K) * T := by
    change T * -(T.transpose * K * T) = (-K) * T
    rw [mul_neg, neg_mul]
    congr 1
    rw [← mul_assoc, ← mul_assoc, hTT', one_mul]
  calc
    A = (-(1/2 : ℝ)) • Y + (-K) * (-H) := by simpa using ha
    _ = T * blk1 n r e * T.transpose + (-K) * (T * blk2 n r e * T.transpose) := by
      rw [hD,hB]
    _ = T * (blk1 n r e + S * blk2 n r e) * T.transpose := by
      rw [mul_add, add_mul, ← mul_assoc T S, hTS]
      simp only [mul_assoc]

end OMA.R_mo_310979_R1
