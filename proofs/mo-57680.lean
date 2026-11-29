import OMAStatements.S_mo_57680

open Matrix OMA.S_mo_57680

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_57680.main) := by
  intro hmain
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1
  have hLsymm : L.IsSymm := by
    ext i j
    rfl
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ => 1
  have hLB : L = Bᴴ * B := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
    change (1 : ℝ) = star (1 : ℝ) * 1
    rw [star_one, one_mul]
  have hLpsd : L.PosSemidef := hLB ▸ Matrix.posSemidef_conjTranspose_mul_self B
  have hLnn : ∀ i j, 0 ≤ L i j := fun _ _ => zero_le_one
  have hLirred : Irred L := by
    rintro ⟨σ, m, hm0, hm2, hzero⟩
    have h1 : L (σ 1) (σ 0) = 0 :=
      hzero 1 0 (by show m ≤ 1; omega) (by show 0 < m; omega)
    exact one_ne_zero h1
  let s : ℂ := ⟨3, 3⟩
  have hsre : 0 < s.re := by
    change (0 : ℝ) < 3
    norm_num
  let M0 : Matrix (Fin 2) (Fin 2) ℂ := M s L
  have hM00 : M0 0 0 = s - 1 := by
    change (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 - ((1 : ℝ) : ℂ) = s - 1
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_one]
  have hM11 : M0 1 1 = s - 1 := by
    change (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 - ((1 : ℝ) : ℂ) = s - 1
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_one]
  have hM01 : M0 0 1 = -1 := by
    change (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 - ((1 : ℝ) : ℂ) = -1
    rw [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero,
      Complex.ofReal_one, zero_sub]
  have hM10 : M0 1 0 = -1 := by
    change (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 - ((1 : ℝ) : ℂ) = -1
    rw [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_zero,
      Complex.ofReal_one, zero_sub]
  have hspec : ∀ μ ∈ spectrum ℂ M0, 0 < μ.re := by
    intro μ hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.det_fin_two] at hμ
    have h00 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M0) 0 0 = μ - (s - 1) := by
      change (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 - M0 0 0 = μ - (s - 1)
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hM00]
    have h11 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M0) 1 1 = μ - (s - 1) := by
      change (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 - M0 1 1 = μ - (s - 1)
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hM11]
    have h01 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M0) 0 1 = 1 := by
      change (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 - M0 0 1 = 1
      rw [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, hM01,
        zero_sub, neg_neg]
    have h10 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M0) 1 0 = 1 := by
      change (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 - M0 1 0 = 1
      rw [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_zero, hM10,
        zero_sub, neg_neg]
    rw [h00, h11, h01, h10] at hμ
    have hfac : (μ - s) * (μ - (s - 2)) = 0 := by linear_combination hμ
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1]
      exact hsre
    · rw [sub_eq_zero.mp h2, Complex.sub_re, Complex.re_ofNat]
      change (0 : ℝ) < 3 - 2
      norm_num
  let d : ℂ := ⟨2 / 15, -7 / 30⟩
  let o : ℂ := ⟨-1 / 30, -1 / 15⟩
  have hdiag : (s - 1) * d + (-1) * o = 1 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
      dsimp only [s, d, o]
      norm_num
    · simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
      dsimp only [s, d, o]
      norm_num
  have hoff : (s - 1) * o + (-1) * d = 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.zero_re]
      dsimp only [s, d, o]
      norm_num
    · simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.zero_im]
      dsimp only [s, d, o]
      norm_num
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = j then d else o
  have hMN : M0 * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl
    · rw [hM00, hM01, Matrix.one_apply_eq]
      exact hdiag
    · rw [hM00, hM01, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact hoff
    · rw [hM10, hM11, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), add_comm]
      exact hoff
    · rw [hM10, hM11, Matrix.one_apply_eq, add_comm]
      exact hdiag
  have hpos := hmain 2 L hLsymm hLpsd hLnn hLirred s hsre hspec 0 1
  have hinv : M0⁻¹ = N := Matrix.inv_eq_right_inv hMN
  change 0 < (M0⁻¹ 0 1).re at hpos
  rw [hinv] at hpos
  change (0 : ℝ) < -1 / 30 at hpos
  norm_num at hpos
