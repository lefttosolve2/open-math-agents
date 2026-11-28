import OMAStatements.S_mo_259828

open scoped MatrixOrder

namespace OMA.S_mo_259828_Disproof

private def C_ex : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ
  | 0 => !![1; 0]
  | 1 => !![0; 1]
  | 2 => !![1; 1]

private def P_ex : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ
  | 0 => !![1]
  | 1 => !![1]
  | 2 => !![5]

private def Q_ex : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

private lemma C_ex_inj (i : Fin 3) : Function.Injective (C_ex i).mulVec := by
  intro v w h
  ext k
  fin_cases k
  fin_cases i
  · have h0 := congr_fun h 0
    simpa [C_ex, Matrix.mulVec, dotProduct] using h0
  · have h1 := congr_fun h 1
    simpa [C_ex, Matrix.mulVec, dotProduct] using h1
  · have h0 := congr_fun h 0
    simpa [C_ex, Matrix.mulVec, dotProduct] using h0

private lemma C_ex_surj :
    Function.Surjective (fun v : Fin 3 → Fin 1 → ℝ => ∑ i, (C_ex i).mulVec (v i)) := by
  intro w
  refine ⟨fun i _ => match i with | 0 => w 0 | 1 => w 1 | 2 => 0, ?_⟩
  ext k
  fin_cases k <;>
    simp [Fin.sum_univ_three, C_ex, Matrix.mulVec, dotProduct]

private lemma P_ex_posDef (i : Fin 3) : (P_ex i).PosDef := by
  refine ⟨?_, ?_⟩
  · ext a b
    fin_cases a; fin_cases b; fin_cases i <;> simp [P_ex]
  · intro x hx
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      exact Finsupp.ext fun k => by fin_cases k; exact h0
    have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    fin_cases i <;>
      · simp only [P_ex, Finsupp.sum_fintype, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_fin_one, star_trivial, zero_mul, mul_zero,
          implies_true]
        linarith

private lemma Q_ex_posDef : Q_ex.PosDef := by
  refine ⟨?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [Q_ex]
  · intro x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      exact Finsupp.ext fun k => by fin_cases k; exact h.1; exact h.2
    simp only [Finsupp.sum_fintype, Fin.sum_univ_two, Q_ex,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_trivial, zero_mul, mul_zero, add_zero, implies_true]
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [mul_self_pos.mpr h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private lemma Q_ex_range :
    ∃ A : Matrix (Fin 1) (Fin 1) ℝ, ∑ i, C_ex i * A * (C_ex i).transpose = Q_ex := by
  refine ⟨!![1], ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, C_ex, Q_ex, Matrix.vecMul, dotProduct] <;> norm_num

private lemma inv_sqrt_sq_mul (M : Matrix (Fin 1) (Fin 1) ℝ) (hM : 0 < M 0 0) :
    ((CFC.sqrt M)⁻¹ 0 0) * ((CFC.sqrt M)⁻¹ 0 0) * M 0 0 = 1 := by
  have hM_psd : M.PosSemidef := by
    refine ⟨?_, ?_⟩
    · ext a b
      fin_cases a; fin_cases b; simp
    · intro x
      simp only [Finsupp.sum_fintype, Fin.sum_univ_one, star_trivial, zero_mul, mul_zero,
        implies_true]
      nlinarith [sq_nonneg (x 0)]
  have hM_nonneg : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ M :=
    Matrix.nonneg_iff_posSemidef.mpr hM_psd
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM_nonneg
  have hs_sq : CFC.sqrt M 0 0 * CFC.sqrt M 0 0 = M 0 0 := by
    have h := congr_fun (congr_fun hsq 0) 0
    simpa [Matrix.mul_apply] using h
  have hs_ne : CFC.sqrt M 0 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs_sq
    linarith
  have hdet : IsUnit (CFC.sqrt M).det := by
    rw [Matrix.det_fin_one]
    exact isUnit_iff_ne_zero.mpr hs_ne
  have hinv : (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 := Matrix.nonsing_inv_mul _ hdet
  have hinv0 : (CFC.sqrt M)⁻¹ 0 0 * CFC.sqrt M 0 0 = 1 := by
    have h := congr_fun (congr_fun hinv 0) 0
    simpa [Matrix.mul_apply] using h
  calc
    (CFC.sqrt M)⁻¹ 0 0 * (CFC.sqrt M)⁻¹ 0 0 * M 0 0
        = (CFC.sqrt M)⁻¹ 0 0 * (CFC.sqrt M)⁻¹ 0 0 * (CFC.sqrt M 0 0 * CFC.sqrt M 0 0) := by
            rw [hs_sq]
    _ = ((CFC.sqrt M)⁻¹ 0 0 * CFC.sqrt M 0 0) * ((CFC.sqrt M)⁻¹ 0 0 * CFC.sqrt M 0 0) := by
            ring
    _ = 1 := by rw [hinv0, mul_one]

private lemma posDef_quad_pos (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.PosDef)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    0 < v 0 * (X 0 0 * v 0 + X 0 1 * v 1) + v 1 * (X 1 0 * v 0 + X 1 1 * v 1) := by
  let xf : Fin 2 →₀ ℝ := Finsupp.equivFunOnFinite.symm v
  have hxf_apply : ∀ k, xf k = v k := fun _ => rfl
  have hxf : xf ≠ 0 := by
    intro h
    apply hv
    ext k
    have hk := congr_arg (fun f : Fin 2 →₀ ℝ => f k) h
    simpa [hxf_apply] using hk
  have h := hX.2 (x := xf) hxf
  simp only [Finsupp.sum_fintype, Fin.sum_univ_two, star_trivial, hxf_apply,
    zero_mul, mul_zero, add_zero, implies_true] at h
  linarith

end OMA.S_mo_259828_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259828.main) := by
  intro hmain
  obtain ⟨X, hX, hEq⟩ :=
    hmain 3 2 1 (by norm_num) (by norm_num) (by norm_num)
      OMA.S_mo_259828_Disproof.C_ex
      OMA.S_mo_259828_Disproof.P_ex
      OMA.S_mo_259828_Disproof.Q_ex
      OMA.S_mo_259828_Disproof.C_ex_inj
      OMA.S_mo_259828_Disproof.C_ex_surj
      OMA.S_mo_259828_Disproof.P_ex_posDef
      OMA.S_mo_259828_Disproof.Q_ex_posDef
      OMA.S_mo_259828_Disproof.Q_ex_range
  let M0 := (OMA.S_mo_259828_Disproof.C_ex 0).transpose * X * OMA.S_mo_259828_Disproof.C_ex 0
  let M1 := (OMA.S_mo_259828_Disproof.C_ex 1).transpose * X * OMA.S_mo_259828_Disproof.C_ex 1
  let M2 := (OMA.S_mo_259828_Disproof.C_ex 2).transpose * X * OMA.S_mo_259828_Disproof.C_ex 2
  have hM0_eq : M0 0 0 = X 0 0 := by
    simp [M0, OMA.S_mo_259828_Disproof.C_ex, Matrix.mul_apply, Fin.sum_univ_two]
  have hM1_eq : M1 0 0 = X 1 1 := by
    simp [M1, OMA.S_mo_259828_Disproof.C_ex, Matrix.mul_apply, Fin.sum_univ_two]
  have hM2_eq : M2 0 0 = X 0 0 + X 0 1 + X 1 0 + X 1 1 := by
    simp [M2, OMA.S_mo_259828_Disproof.C_ex, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hM0_pos : 0 < M0 0 0 := by
    rw [hM0_eq]
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h; have := congr_fun h 0; simp at this
    simpa using OMA.S_mo_259828_Disproof.posDef_quad_pos X hX ![1, 0] hv
  have hM1_pos : 0 < M1 0 0 := by
    rw [hM1_eq]
    have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
      intro h; have := congr_fun h 1; simp at this
    simpa using OMA.S_mo_259828_Disproof.posDef_quad_pos X hX ![0, 1] hv
  have hM2_pos : 0 < M2 0 0 := by
    rw [hM2_eq]
    have hv : (![1, 1] : Fin 2 → ℝ) ≠ 0 := by
      intro h; have := congr_fun h 0; simp at this
    have h := OMA.S_mo_259828_Disproof.posDef_quad_pos X hX ![1, 1] hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    linarith
  have hr0 := OMA.S_mo_259828_Disproof.inv_sqrt_sq_mul M0 hM0_pos
  have hr1 := OMA.S_mo_259828_Disproof.inv_sqrt_sq_mul M1 hM1_pos
  have hr2 := OMA.S_mo_259828_Disproof.inv_sqrt_sq_mul M2 hM2_pos
  have h01 : (∑ i, OMA.S_mo_259828.summand (OMA.S_mo_259828_Disproof.C_ex i)
      (OMA.S_mo_259828_Disproof.P_ex i) X) 0 1 = 1 := by
    rw [hEq]; simp [OMA.S_mo_259828_Disproof.Q_ex]
  have h00 : (∑ i, OMA.S_mo_259828.summand (OMA.S_mo_259828_Disproof.C_ex i)
      (OMA.S_mo_259828_Disproof.P_ex i) X) 0 0 = 2 := by
    rw [hEq]; simp [OMA.S_mo_259828_Disproof.Q_ex]
  have h11 : (∑ i, OMA.S_mo_259828.summand (OMA.S_mo_259828_Disproof.C_ex i)
      (OMA.S_mo_259828_Disproof.P_ex i) X) 1 1 = 2 := by
    rw [hEq]; simp [OMA.S_mo_259828_Disproof.Q_ex]
  simp only [Matrix.sum_apply, Fin.sum_univ_three, OMA.S_mo_259828.summand,
    OMA.S_mo_259828_Disproof.C_ex, OMA.S_mo_259828_Disproof.P_ex, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at h01 h00 h11
  change (CFC.sqrt M2)⁻¹ 0 0 * 5 * (CFC.sqrt M2)⁻¹ 0 0 = 1 at h01
  change (CFC.sqrt M0)⁻¹ 0 0 * (CFC.sqrt M0)⁻¹ 0 0 +
      (CFC.sqrt M2)⁻¹ 0 0 * 5 * (CFC.sqrt M2)⁻¹ 0 0 = 2 at h00
  change (CFC.sqrt M1)⁻¹ 0 0 * (CFC.sqrt M1)⁻¹ 0 0 +
      (CFC.sqrt M2)⁻¹ 0 0 * 5 * (CFC.sqrt M2)⁻¹ 0 0 = 2 at h11
  have hX00 : X 0 0 = 1 := by nlinarith
  have hX11 : X 1 1 = 1 := by nlinarith
  have hXsum : X 0 0 + X 0 1 + X 1 0 + X 1 1 = 5 := by nlinarith
  have hv : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have := congr_fun h 0; simp at this
  have hneg := OMA.S_mo_259828_Disproof.posDef_quad_pos X hX ![1, -1] hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hneg
  linarith
