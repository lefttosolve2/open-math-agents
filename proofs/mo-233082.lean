import OMAStatements.S_mo_233082
import Mathlib

namespace OMA.W253c

open Matrix

theorem eig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, V * V.transpose = 1 ∧ V.transpose * V = 1 ∧
      ∃ μ : Fin n → ℝ, (∀ i, 0 < μ i) ∧ M = V * diagonal μ * V.transpose := by
  have hH := hM.isHermitian
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U := hH.eigenvectorUnitary
  have hst : star (U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ).transpose := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨U, ?_, ?_, hH.eigenvalues, fun i => hM.eigenvalues_pos i, ?_⟩
  · rw [← hst]; exact Unitary.mul_star_self_of_mem U.2
  · rw [← hst]; exact Unitary.star_mul_self_of_mem U.2
  · rw [← hst]
    have hc : (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℝ) = hH.eigenvalues := by
      ext i; simp
    rw [hc] at hs
    exact hs

theorem detne {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (h : A = T * T.transpose) :
    IsUnit T := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  have := hA.det_pos
  rw [h, det_mul, det_transpose, h0, mul_zero] at this
  exact lt_irrefl _ this

theorem existsT {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (hC : C.PosDef) :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      IsUnit T ∧ A = T * T.transpose ∧ T.transpose * C * T = diagonal d ∧ (∀ i, 0 < d i) := by
  obtain ⟨U, hU1, hU2, l, hl, hAU⟩ := eig A hA
  set S := U * diagonal (fun i => Real.sqrt (l i)) with hS
  have hSS : A = S * S.transpose := by
    rw [hS, transpose_mul, diagonal_transpose, hAU]
    have : diagonal l = diagonal (fun i => Real.sqrt (l i)) * diagonal (fun i => Real.sqrt (l i)) := by
      rw [diagonal_mul_diagonal]
      congr 1; ext i; rw [Real.mul_self_sqrt (hl i).le]
    rw [this]; simp only [Matrix.mul_assoc]
  have hSu : IsUnit S := detne A S hA hSS
  have hM : (S.transpose * C * S).PosDef := by
    have := hC.conjTranspose_mul_mul_same (B := S) (mulVec_injective_iff_isUnit.2 hSu)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨V, hV1, hV2, μ, hμ, hMV⟩ := eig _ hM
  have hAT : A = S * V * (S * V).transpose := by
    rw [transpose_mul, hSS]
    calc S * S.transpose = S * (V * V.transpose) * S.transpose := by rw [hV1, Matrix.mul_one]
      _ = S * V * (V.transpose * S.transpose) := by simp only [Matrix.mul_assoc]
  refine ⟨S * V, μ, detne A (S * V) hA hAT, hAT, ?_, hμ⟩
  · rw [transpose_mul]
    calc V.transpose * S.transpose * C * (S * V) = V.transpose * (S.transpose * C * S) * V := by
          simp only [Matrix.mul_assoc]
      _ = diagonal μ := by
          rw [hMV]
          calc V.transpose * (V * diagonal μ * V.transpose) * V
              = (V.transpose * V) * diagonal μ * (V.transpose * V) := by simp only [Matrix.mul_assoc]
            _ = diagonal μ := by rw [hV2, Matrix.one_mul, Matrix.mul_one]

theorem lossE {n : ℕ} (A C T X : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T.det) (hX : IsUnit X.det)
    (hA : A = T * T.transpose) :
    T⁻¹ * (A * X + X⁻¹ * C - 1) * T =
      T.transpose * X * T + (T.transpose * X * T)⁻¹ * (T.transpose * C * T) - 1 := by
  have hTt : IsUnit T.transpose.det := by rw [det_transpose]; exact hT
  have e1 : T⁻¹ * T = 1 := nonsing_inv_mul T hT
  have e2 : T.transpose⁻¹ * T.transpose = 1 := nonsing_inv_mul _ hTt
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  congr 1
  · congr 1
    · calc T⁻¹ * (T * T.transpose * X) * T = (T⁻¹ * T) * T.transpose * X * T := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [e1, Matrix.one_mul]
    · calc T⁻¹ * (X⁻¹ * C) * T = T⁻¹ * X⁻¹ * (T.transpose⁻¹ * T.transpose) * C * T := by
            rw [e2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]

theorem diag_inv {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosDef) (i : Fin n) :
    1 ≤ Y i i * Y⁻¹ i i := by
  set e : Fin n → ℝ := Pi.single i 1
  set c := Y⁻¹ i i
  have hc : 0 < c := hY.inv.diag_pos
  have hYu : IsUnit Y.det := (isUnit_iff_isUnit_det Y).1 hY.isUnit
  set w := Y⁻¹ *ᵥ e
  have hYw : Y *ᵥ w = e := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hYu, one_mulVec]
  have hsym : Y.transpose = Y := by
    have := hY.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    exact this
  set v := c • e - w
  have hnn := hY.posSemidef.dotProduct_mulVec_nonneg v
  have hstar : star v = v := by ext j; simp
  rw [hstar] at hnn
  have h1 : e ⬝ᵥ (Y *ᵥ e) = Y i i := by simp [e]
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have h2 : w ⬝ᵥ (Y *ᵥ e) = 1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hYw, hee]
  have h3 : w ⬝ᵥ e = c := by simp [w, e, c]
  have h4 : e ⬝ᵥ w = c := by rw [dotProduct_comm, h3]
  have hYv : Y *ᵥ v = c • (Y *ᵥ e) - e := by
    simp only [v, mulVec_sub, mulVec_smul, hYw]
  rw [hYv] at hnn
  simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    h1, h2, h3, hee] at hnn
  nlinarith

theorem best_pos (d : ℝ) (hd : 0 < d) : 0 < OMA.S_mo_233082.best d := by
  unfold OMA.S_mo_233082.best
  split_ifs
  · have := Real.sqrt_nonneg (1 - 4 * d); linarith
  · exact Real.sqrt_pos.2 hd

theorem best_val (d : ℝ) (hd : 0 < d) :
    (OMA.S_mo_233082.best d + (OMA.S_mo_233082.best d)⁻¹ * d - 1) ^ 2 =
      (max 0 (2 * Real.sqrt d - 1)) ^ 2 := by
  have hb := best_pos d hd
  unfold OMA.S_mo_233082.best at hb ⊢
  split_ifs with h
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - 4 * d by linarith)
    have hsd : Real.sqrt d ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    rw [max_eq_left (by linarith)]
    rw [if_pos h] at hb
    have : (1 + Real.sqrt (1 - 4 * d)) / 2 + ((1 + Real.sqrt (1 - 4 * d)) / 2)⁻¹ * d - 1 = 0 := by
      field_simp
      nlinarith
    rw [this]
  · have hsd : 1 / 2 < Real.sqrt d := by
      rw [Real.lt_sqrt (by norm_num)]; linarith [not_le.1 h]
    rw [max_eq_right (by linarith)]
    have hs := Real.sq_sqrt hd.le
    rw [if_neg h] at hb
    congr 1
    field_simp
    nlinarith

theorem lower (d y c : ℝ) (hd : 0 < d) (hy : 0 < y) (hc : 0 < c) (hyc : 1 ≤ y * c) :
    (max 0 (2 * Real.sqrt d - 1)) ^ 2 ≤ (y + c * d - 1) ^ 2 := by
  have hs := Real.sq_sqrt hd.le
  have hsn := Real.sqrt_nonneg d
  have hcd : d ≤ y * (c * d) := by nlinarith
  have hamgm : 2 * Real.sqrt d ≤ y + c * d := by
    nlinarith [sq_nonneg (y - Real.sqrt d), mul_pos hy hy]
  rcases le_total (2 * Real.sqrt d - 1) 0 with h | h
  · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [max_eq_right h]
    exact pow_le_pow_left₀ h (by linarith) 2

theorem sum_diag {n : ℕ} (v : Fin n → ℝ) :
    ∑ i, ∑ j, (diagonal v i j) ^ 2 = ∑ i, (v i) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  simp [diagonal_apply, ite_pow]

end OMA.W253c

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_233082.main := by
  intro n A C hA hC
  obtain ⟨T, d, hTu, hAT, hD, hd⟩ := OMA.W253c.existsT A C hA hC
  refine ⟨T, d, hTu, hAT, hD, hd, ?_⟩
  intro B
  have hTd : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hTu
  have hTtd : IsUnit T.transpose.det := by rw [det_transpose]; exact hTd
  set b : Fin n → ℝ := OMA.S_mo_233082.best ∘ d with hb
  have hbp : ∀ i, 0 < b i := fun i => OMA.W253c.best_pos (d i) (hd i)
  have hBpd : B.PosDef := by
    have hinj : Function.Injective (T⁻¹).mulVec := by
      apply mulVec_injective_iff_isUnit.2
      exact (isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det T hTd)
    have := (PosDef.diagonal hbp).conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv] at this
  have hY : T.transpose * B * T = diagonal b := by
    show T.transpose * (T.transpose⁻¹ * diagonal b * T⁻¹) * T = diagonal b
    calc T.transpose * (T.transpose⁻¹ * diagonal b * T⁻¹) * T
        = (T.transpose * T.transpose⁻¹) * diagonal b * (T⁻¹ * T) := by simp only [Matrix.mul_assoc]
      _ = diagonal b := by
          rw [mul_nonsing_inv _ hTtd, nonsing_inv_mul _ hTd, Matrix.one_mul, Matrix.mul_one]
  have hYinv : (diagonal b)⁻¹ = diagonal (fun i => (b i)⁻¹) := by
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; exact inv_mul_cancel₀ (hbp i).ne'
  have hlossB : OMA.S_mo_233082.loss A B C T = ∑ i, (b i + (b i)⁻¹ * d i - 1) ^ 2 := by
    unfold OMA.S_mo_233082.loss
    simp only
    rw [OMA.W253c.lossE A C T B hTd ((isUnit_iff_isUnit_det B).1 hBpd.isUnit) hAT, hY, hD, hYinv,
      diagonal_mul_diagonal]
    have hdg : diagonal b + diagonal (fun i => (b i)⁻¹ * d i) - 1 =
        diagonal (fun i => b i + (b i)⁻¹ * d i - 1) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply, hij]
    rw [hdg, OMA.W253c.sum_diag]
  refine ⟨hBpd, ?_, ?_⟩
  · rw [hlossB]
    apply Finset.sum_congr rfl
    intro i _
    exact OMA.W253c.best_val (d i) (hd i)
  · intro X hX
    rw [hlossB]
    unfold OMA.S_mo_233082.loss
    simp only
    rw [OMA.W253c.lossE A C T X hTd ((isUnit_iff_isUnit_det X).1 hX.isUnit) hAT, hD]
    set Y := T.transpose * X * T with hYdef
    have hYpd : Y.PosDef := by
      have := hX.conjTranspose_mul_mul_same (B := T) (mulVec_injective_iff_isUnit.2 hTu)
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    calc ∑ i, (b i + (b i)⁻¹ * d i - 1) ^ 2
        ≤ ∑ i, (Y i i + Y⁻¹ i i * d i - 1) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hbv : (b i + (b i)⁻¹ * d i - 1) ^ 2 = (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 :=
            OMA.W253c.best_val (d i) (hd i)
          rw [hbv]
          exact OMA.W253c.lower (d i) (Y i i) (Y⁻¹ i i) (hd i) hYpd.diag_pos hYpd.inv.diag_pos
            (OMA.W253c.diag_inv Y hYpd i)
      _ ≤ ∑ i, ∑ j, ((Y + Y⁻¹ * diagonal d - 1) i j) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have : (Y + Y⁻¹ * diagonal d - 1) i i = Y i i + Y⁻¹ i i * d i - 1 := by
            simp [mul_diagonal]
          rw [← this]
          exact Finset.single_le_sum (f := fun j => ((Y + Y⁻¹ * diagonal d - 1) i j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
