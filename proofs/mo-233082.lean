import OMAStatements.S_mo_233082
import Mathlib

/-!
# mo-233082: least-squares solution of the matrix equation `A B + B⁻¹ C = 1`

AI-assisted (Claude). Credit: @timlantin. Source: MathOverflow question 233082.

Proof sketch. Diagonalize `A = U diag(a) Uᵀ`, put `S = U diag(√a)` so `A = S Sᵀ`, and
diagonalize the positive definite `Sᵀ C S = V diag(d) Vᵀ`. With `T = S V` we get `A = T Tᵀ`
and `Tᵀ C T = diag(d)`. For any `X`, writing `Y = Tᵀ X T`, the residual in the basis `T` is
`Y + Y⁻¹ diag(d) - 1`. For the claimed optimum `Y = diag(best d)` and the loss is a sum of
scalar terms equal to `max 0 (2√d - 1)` squared. For a general positive definite `X` the loss
dominates the sum of squared diagonal entries `Y i i + Y⁻¹ i i * d i - 1`, and
`Y i i * Y⁻¹ i i ≥ 1` gives `Y i i + Y⁻¹ i i * d i ≥ 2√(d i)`.
-/

namespace OMA.P233082

open Matrix OMA.S_mo_233082

/-- Orthogonal diagonalization of a real positive definite matrix. -/
theorem diag_exists {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ * M * U = diagonal d ∧ ∀ i, 0 < d i := by
  refine ⟨(hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), hM.1.eigenvalues, ?_, ?_, ?_,
    hM.eigenvalues_pos⟩
  · have h := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  · have h := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  · have h := hM.1.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

theorem isUnit_of_eq {n : ℕ} {A T : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (h : A = T * Tᵀ) : IsUnit T := by
  rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
  rw [h, det_mul, det_transpose] at hA
  exact isUnit_of_mul_isUnit_left hA

/-- Simultaneous reduction. -/
theorem reduce {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (hC : C.PosDef) :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      IsUnit T ∧ A = T * Tᵀ ∧ Tᵀ * C * T = diagonal d ∧ ∀ i, 0 < d i := by
  obtain ⟨U, a, hU1, hU2, hUA, ha⟩ := diag_exists A hA
  set S : Matrix (Fin n) (Fin n) ℝ := U * diagonal (fun i => Real.sqrt (a i)) with hS
  have hAS : A = S * Sᵀ := by
    have h1 : A = U * diagonal a * Uᵀ := by
      calc A = (U * Uᵀ) * A * (U * Uᵀ) := by rw [hU2]; simp
        _ = U * (Uᵀ * A * U) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * diagonal a * Uᵀ := by rw [hUA]
    have h2 : diagonal (fun i => Real.sqrt (a i)) * diagonal (fun i => Real.sqrt (a i))
        = diagonal a := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      exact Real.mul_self_sqrt (ha i).le
    rw [h1, hS, transpose_mul, diagonal_transpose, ← h2]
    simp only [Matrix.mul_assoc]
  have hSu : IsUnit S := isUnit_of_eq hA.isUnit hAS
  have hM : (Sᵀ * C * S).PosDef := by
    have := hC.conjTranspose_mul_mul_same (B := S) (mulVec_injective_of_isUnit hSu)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨V, d, hV1, hV2, hVM, hd⟩ := diag_exists _ hM
  have hAT : A = (S * V) * (S * V)ᵀ := by
    calc A = S * Sᵀ := hAS
      _ = S * (V * Vᵀ) * Sᵀ := by rw [hV2]; simp
      _ = (S * V) * (S * V)ᵀ := by rw [transpose_mul S V]; simp only [Matrix.mul_assoc]
  refine ⟨S * V, d, isUnit_of_eq hA.isUnit hAT, hAT, ?_, hd⟩
  rw [← hVM, transpose_mul S V]
  simp only [Matrix.mul_assoc]

/-- The residual in the basis `T`. -/
theorem loss_eq {n : ℕ} {A C T : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hT : IsUnit T) (hA : A = T * Tᵀ) (hD : Tᵀ * C * T = diagonal d)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    loss A X C T = ∑ i, ∑ j,
      ((Tᵀ * X * T + (Tᵀ * X * T)⁻¹ * diagonal d - 1) i j) ^ 2 := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hT
  have h1 : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hdet
  have h2 : Tᵀ⁻¹ * Tᵀ = 1 := Matrix.nonsing_inv_mul _ (by rwa [det_transpose])
  have hE : T⁻¹ * (A * X + X⁻¹ * C - 1) * T
      = Tᵀ * X * T + (Tᵀ * X * T)⁻¹ * diagonal d - 1 := by
    have t1 : T⁻¹ * (A * X) * T = Tᵀ * X * T := by
      calc T⁻¹ * (A * X) * T = (T⁻¹ * T) * (Tᵀ * X * T) := by
            rw [hA]; simp only [Matrix.mul_assoc]
        _ = Tᵀ * X * T := by rw [h1, Matrix.one_mul]
    have t2 : (Tᵀ * X * T)⁻¹ * diagonal d = T⁻¹ * (X⁻¹ * C) * T := by
      calc (Tᵀ * X * T)⁻¹ * diagonal d
          = T⁻¹ * (X⁻¹ * ((Tᵀ⁻¹ * Tᵀ) * (C * T))) := by
            rw [← hD, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
            simp only [Matrix.mul_assoc]
        _ = T⁻¹ * (X⁻¹ * C) * T := by
            rw [h2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [t2, ← t1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, h1]
  unfold loss
  simp only [hE]

/-- For a positive definite matrix, `Y i i * Y⁻¹ i i ≥ 1`. -/
theorem diag_mul_inv_diag {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) (i : Fin n) :
    1 ≤ Y i i * Y⁻¹ i i := by
  have hdet : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).1 hY.isUnit
  have hYZ : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hdet
  have hZY : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y hdet
  have hZ : Y⁻¹.PosDef := hY.inv
  have hZt : Y⁻¹ᵀ = Y⁻¹ := by
    have := hZ.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  set z : ℝ := Y⁻¹ i i with hz
  have hzpos : 0 < z := hZ.diag_pos
  have key : (z • (1 : Matrix (Fin n) (Fin n) ℝ) - Y⁻¹)ᵀ * Y * (z • 1 - Y⁻¹)
      = (z * z) • Y - (2 * z) • (1 : Matrix (Fin n) (Fin n) ℝ) + Y⁻¹ := by
    rw [transpose_sub, transpose_smul, transpose_one, hZt]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hZY, hYZ]
    module
  have hps : ((z • (1 : Matrix (Fin n) (Fin n) ℝ) - Y⁻¹)ᵀ * Y * (z • 1 - Y⁻¹)).PosSemidef := by
    have := hY.posSemidef.conjTranspose_mul_mul_same (z • (1 : Matrix (Fin n) (Fin n) ℝ) - Y⁻¹)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h0 := hps.diag_nonneg (i := i)
  rw [key] at h0
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h0
  rw [← hz] at h0
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos hzpos hzpos]

theorem scalar_lower {y z d : ℝ} (hy : 0 < y) (hz : 0 < z) (hyz : 1 ≤ y * z) (hd : 0 < d) :
    (max 0 (2 * Real.sqrt d - 1)) ^ 2 ≤ (y + z * d - 1) ^ 2 := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  set s := Real.sqrt d
  have h1 : 2 * s ≤ y + z * d := by
    by_contra hcon
    push Not at hcon
    have h3 : 0 ≤ (y * z - 1) * s ^ 2 := mul_nonneg (sub_nonneg.2 hyz) (sq_nonneg s)
    have h4 : y * (y + z * d) < y * (2 * s) := mul_lt_mul_of_pos_left hcon hy
    rw [← hsq] at h4
    nlinarith [sq_nonneg (y - s)]
  rcases le_total (2 * s - 1) 0 with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg (y + z * d - 1)]
  · rw [max_eq_right h]
    exact pow_le_pow_left₀ h (by linarith) 2

theorem scalar_best {d : ℝ} (hd : 0 < d) :
    0 < best d ∧ (best d + (best d)⁻¹ * d - 1) ^ 2 = (max 0 (2 * Real.sqrt d - 1)) ^ 2 := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  unfold best
  split_ifs with h
  · have hr : 0 ≤ Real.sqrt (1 - 4 * d) := Real.sqrt_nonneg _
    have hr2 : Real.sqrt (1 - 4 * d) ^ 2 = 1 - 4 * d := Real.sq_sqrt (by linarith)
    set r := Real.sqrt (1 - 4 * d)
    have hb : 0 < (1 + r) / 2 := by positivity
    refine ⟨hb, ?_⟩
    have hle : 2 * Real.sqrt d - 1 ≤ 0 := by nlinarith
    rw [max_eq_left hle]
    have : (1 + r) / 2 + ((1 + r) / 2)⁻¹ * d - 1 = 0 := by
      field_simp
      nlinarith
    rw [this]
  · push Not at h
    refine ⟨hs, ?_⟩
    have hge : 0 ≤ 2 * Real.sqrt d - 1 := by nlinarith
    rw [max_eq_right hge]
    have : Real.sqrt d + (Real.sqrt d)⁻¹ * d - 1 = 2 * Real.sqrt d - 1 := by
      nth_rewrite 3 [← hsq]
      field_simp
      ring
    rw [this]

theorem main_aux (n : ℕ) (A C : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (hC : C.PosDef) :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      IsUnit T ∧ A = T * T.transpose ∧
      T.transpose * C * T = Matrix.diagonal d ∧ (∀ i, 0 < d i) ∧
      let B := T.transpose⁻¹ * Matrix.diagonal (best ∘ d) * T⁻¹
      B.PosDef ∧ loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → loss A B C T ≤ loss A X C T := by
  obtain ⟨T, d, hT, hAT, hD, hd⟩ := reduce A C hA hC
  refine ⟨T, d, hT, hAT, hD, hd, ?_⟩
  intro B
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hT
  have h1 : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hdet
  have h2 : Tᵀ * Tᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rwa [det_transpose])
  have hbpos : ∀ i, 0 < (best ∘ d) i := fun i => (scalar_best (hd i)).1
  have hBpd : B.PosDef := by
    have hTi : IsUnit T⁻¹ := (Matrix.isUnit_nonsing_inv_iff).2 hT
    have := (PosDef.diagonal hbpos).conjTranspose_mul_mul_same (B := T⁻¹)
      (mulVec_injective_of_isUnit hTi)
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv] at this
  have hY : Tᵀ * B * T = diagonal (best ∘ d) := by
    calc Tᵀ * B * T = (Tᵀ * Tᵀ⁻¹) * diagonal (best ∘ d) * (T⁻¹ * T) := by
          simp only [B, Matrix.mul_assoc]
      _ = diagonal (best ∘ d) := by rw [h1, h2]; simp
  have hYi : (diagonal (best ∘ d))⁻¹ = diagonal (fun i => ((best ∘ d) i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hbpos i).ne'
  have hLB : loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 := by
    rw [loss_eq hT hAT hD, hY, hYi, diagonal_mul_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.add_apply, Matrix.sub_apply, diagonal_apply_eq, Matrix.one_apply_eq]
      exact (scalar_best (hd i)).2
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hji), Matrix.one_apply_ne (Ne.symm hji)]
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨hBpd, hLB, ?_⟩
  intro X hX
  rw [hLB, loss_eq hT hAT hD]
  have hYpd : (Tᵀ * X * T).PosDef := by
    have := hX.conjTranspose_mul_mul_same (B := T) (mulVec_injective_of_isUnit hT)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine Finset.sum_le_sum fun i _ => ?_
  have hterm : (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2
      ≤ ((Tᵀ * X * T + (Tᵀ * X * T)⁻¹ * diagonal d - 1) i i) ^ 2 := by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.one_apply_eq]
    exact scalar_lower hYpd.diag_pos hYpd.inv.diag_pos (diag_mul_inv_diag hYpd i) (hd i)
  refine hterm.trans ?_
  exact Finset.single_le_sum
    (f := fun j => ((Tᵀ * X * T + (Tᵀ * X * T)⁻¹ * diagonal d - 1) i j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

end OMA.P233082

theorem OMA.solution : type_of% @OMA.S_mo_233082.main := fun n A C hA hC =>
  OMA.P233082.main_aux n A C hA hC
