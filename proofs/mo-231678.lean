import OMAStatements.S_mo_231678

-- Credit: @Oceanswave

/-!
# Spectral radius lower bound for stochastic matrices with Hermitian blocks (MO 231678)

Choosing every Hermitian block to be `R k = -1` gives
`blockDiagonal (fun _ => 1 - μ • R k) = (1 + μ) • 1`. For any right-stochastic real matrix `A`,
the all-ones vector is an eigenvector of `(1 + μ) • A.map Complex.ofReal` with eigenvalue `1 + μ`.
Hence `1 + μ` lies in the complex spectrum and the spectral radius is at least `‖1 + μ‖₊ ≥ 1`
for every `μ > 0`.
-/

namespace OMA.P_mo_231678

lemma blockDiagonal_one_sub_smul_neg_one {M N : Type} [DecidableEq M] [DecidableEq N] (μ : ℂ) :
    Matrix.blockDiagonal (fun _ : N => (1 : Matrix M M ℂ) - μ • (-1 : Matrix M M ℂ)) =
      (1 + μ) • (1 : Matrix (M × N) (M × N) ℂ) := by
  have hfun : (fun _ : N => (1 : Matrix M M ℂ) - μ • (-1 : Matrix M M ℂ)) =
      (1 + μ) • (1 : N → Matrix M M ℂ) := by
    funext _
    simp only [smul_neg, sub_neg_eq_add, Pi.smul_apply, Pi.one_apply, add_smul, one_smul]
  rw [hfun, Matrix.blockDiagonal_smul, Matrix.blockDiagonal_one]

lemma mem_spectrum_of_mulVec_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (lam : ℂ) (v : ι → ℂ) (hv : v ≠ 0) (hBv : B.mulVec v = lam • v) :
    lam ∈ spectrum ℂ B := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hC : (algebraMap ℂ (Matrix ι ι ℂ) lam - B).mulVec v = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hBv, sub_self]
  have h0 : v = 0 := by
    calc
      v = (1 : Matrix ι ι ℂ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((u⁻¹ : (Matrix ι ι ℂ)ˣ).val * u.val).mulVec v := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = (u⁻¹ : (Matrix ι ι ℂ)ˣ).val.mulVec (u.val.mulVec v) :=
        (Matrix.mulVec_mulVec v _ _).symm
      _ = (u⁻¹ : (Matrix ι ι ℂ)ˣ).val.mulVec 0 := by rw [hu, hC]
      _ = 0 := Matrix.mulVec_zero _
  exact hv h0

end OMA.P_mo_231678

theorem OMA.solution : type_of% @OMA.S_mo_231678.main := by
  intro M N _ _ _ _ hM hN A _ hrow
  refine ⟨fun _ => (-1 : Matrix M M ℂ), fun _ => Matrix.isHermitian_one.neg, ?_⟩
  intro μ hμ
  rw [OMA.P_mo_231678.blockDiagonal_one_sub_smul_neg_one (μ : ℂ), Matrix.mul_smul, Matrix.mul_one]
  set B : Matrix (M × N) (M × N) ℂ := (1 + (μ : ℂ)) • A.map Complex.ofReal
  set lam : ℂ := 1 + (μ : ℂ)
  set v : M × N → ℂ := fun _ => 1
  have hv : v ≠ 0 := by
    intro h0
    obtain ⟨m0⟩ := hM
    obtain ⟨n0⟩ := hN
    exact one_ne_zero (congrFun h0 (m0, n0))
  have hAv : (A.map Complex.ofReal).mulVec v = v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, v, mul_one, ← Complex.ofReal_sum,
      hrow i, Complex.ofReal_one]
  have hBv : B.mulVec v = lam • v := by
    show (lam • A.map Complex.ofReal).mulVec v = lam • v
    rw [Matrix.smul_mulVec, hAv]
  have hmem : lam ∈ spectrum ℂ B :=
    OMA.P_mo_231678.mem_spectrum_of_mulVec_eq B lam v hv hBv
  have hle_norm : (1 : ℝ) ≤ ‖lam‖ := by
    have hcast : lam = ((1 + μ : ℝ) : ℂ) := by
      simp only [lam, Complex.ofReal_add, Complex.ofReal_one]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hle_nn : (1 : ENNReal) ≤ (‖lam‖₊ : ENNReal) := by
    have hnn : (1 : NNReal) ≤ ‖lam‖₊ := by
      rw [← NNReal.coe_le_coe]
      simpa only [NNReal.coe_one, coe_nnnorm] using hle_norm
    rw [← ENNReal.coe_one]
    exact ENNReal.coe_le_coe.mpr hnn
  unfold spectralRadius
  exact le_iSup₂_of_le lam hmem hle_nn
