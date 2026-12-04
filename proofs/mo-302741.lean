import OMAStatements.S_mo_302741

namespace OMA.P_mo_302741

open OMA.S_mo_302741 Matrix Complex

theorem solution : type_of% @OMA.S_mo_302741.main := by
  intro n k hn _ A
  -- Helper: any unit-modulus complex number has an m-th root of modulus 1 for m > 0!
  have hroot : ∀ (z : ℂ) (m : ℕ), ‖z‖ = 1 → 0 < m → ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ m = z := by
    intro z m hz hm
    let w : ℂ := Complex.exp ((Complex.arg z / (m : ℝ) : ℝ) * Complex.I)
    refine ⟨w, ?_, ?_⟩
    · dsimp only [w]
      rw [Complex.norm_exp_ofReal_mul_I]
    · dsimp only [w]
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * ((Complex.arg z / (m : ℝ) : ℝ) * Complex.I) =
          (Complex.arg z : ℂ) * Complex.I := by
        push_cast
        have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp [hm_ne]
      rw [harg]
      have hpolar := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at hpolar
      exact hpolar
  constructor
  · rintro ⟨U, d, hU, hd, hUAU⟩ ζ hζ
    have hζ_norm : ‖ζ‖ = 1 := by
      have h1 : ‖ζ‖ ^ k = 1 := by rw [← norm_pow, hζ, norm_one]
      have h2 : ‖ζ‖ ^ k = 1 ^ k := by simpa using h1
      exact (pow_left_inj₀ (norm_nonneg ζ) zero_le_one (by omega)).mp h2
    have hUdet_norm : ‖U.det‖ = 1 := by
      have h1 : (Uᴴ * U).det = 1 := by rw [hU, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_conjTranspose] at h1
      have h2 : ‖U.det‖ ^ 2 = 1 := by
        have h3 := congrArg (fun z : ℂ => ‖z‖) h1
        rw [norm_mul, norm_star, norm_one, ← sq] at h3
        exact h3
      nlinarith [norm_nonneg U.det]
    have hratio_norm : ‖ζ / U.det‖ = 1 := by
      rw [norm_div, hζ_norm, hUdet_norm, div_one]
    obtain ⟨lam, hlam_norm, hlam_pow⟩ := hroot (ζ / U.det) n hratio_norm hn
    let W : Matrix (Fin n) (Fin n) ℂ := lam • U
    let phase : ℂ := lam ^ 2
    have hW_unit : Wᴴ * W = 1 := by
      dsimp only [W]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU]
      have hmul : star lam * lam = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]
        norm_num
      rw [hmul, one_smul]
    have hW_det : W.det = ζ := by
      dsimp only [W]
      rw [Matrix.det_smul, Fintype.card_fin, hlam_pow]
      have hU_ne : U.det ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hUdet_norm; norm_num at hUdet_norm
      exact div_mul_cancel₀ ζ hU_ne
    have hphase_norm : ‖phase‖ = 1 := by
      dsimp only [phase]; rw [norm_pow, hlam_norm, one_pow]
    have hWAW : W * A * Wᵀ = phase • diagonal (fun i => (d i : ℂ)) := by
      dsimp only [W, phase]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← sq, hUAU]
    have hdet_eq : phase ^ n * (diagonal (fun i => (d i : ℂ))).det = ζ ^ 2 * A.det := by
      have h1 := congrArg Matrix.det hWAW
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hW_det,
        Matrix.det_smul, Fintype.card_fin] at h1
      rw [← h1]
      ring
    exact ⟨W, d, phase, hW_unit, hW_det, hd, hphase_norm, hWAW, hdet_eq⟩
  · intro h
    obtain ⟨W, d, phase, hW, _, hd, hphase_norm, hWAW, _⟩ := h 1 (one_pow k)
    obtain ⟨μ, hμ_norm, hμ_sq⟩ := hroot phase⁻¹ 2 (by rw [norm_inv, hphase_norm, inv_one]) (by norm_num)
    let U : Matrix (Fin n) (Fin n) ℂ := μ • W
    refine ⟨U, d, ?_, hd, ?_⟩
    · dsimp only [U]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hW]
      have hmul : star μ * μ = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm]
        norm_num
      rw [hmul, one_smul]
    · dsimp only [U]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← sq, hWAW, smul_smul, hμ_sq]
      have hph_ne : phase ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hphase_norm; norm_num at hphase_norm
      rw [inv_mul_cancel₀ hph_ne, one_smul]

end OMA.P_mo_302741

theorem OMA.solution : type_of% @OMA.S_mo_302741.main :=
  OMA.P_mo_302741.solution
