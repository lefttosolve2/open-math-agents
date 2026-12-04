import OMAStatements.S_mo_231678

open Matrix Module.End

theorem OMA.solution : type_of% @OMA.S_mo_231678.main := by
  intro M N _ _ _ _ _ _ A _ hs
  refine ⟨fun _ => -1, fun _ => Matrix.isHermitian_one.neg, ?_⟩
  intro μ hμ
  let z : ℂ := ((1 + μ : ℝ) : ℂ)
  let B : Matrix (M × N) (M × N) ℂ := A.map Complex.ofReal
  have hblock : blockDiagonal (fun _ : N => (1 : Matrix M M ℂ) - (μ : ℂ) • (-1)) =
      z • (1 : Matrix (M × N) (M × N) ℂ) := by
    have hlocal : (1 : Matrix M M ℂ) - (μ : ℂ) • (-1) = z • (1 : Matrix M M ℂ) := by
      simp [z, add_smul, add_comm]
    simp only [hlocal]
    rw [show (fun _ : N => z • (1 : Matrix M M ℂ)) =
      z • (1 : N → Matrix M M ℂ) from rfl, blockDiagonal_smul, blockDiagonal_one]
  change 1 ≤ spectralRadius ℂ (B * _)
  rw [hblock, mul_smul_comm, mul_one]
  have hfixed : B *ᵥ (1 : M × N → ℂ) = 1 := by
    funext i
    simpa [B, mulVec, dotProduct, ← Complex.ofReal_sum] using
      congrArg Complex.ofReal (hs i)
  have hv : HasEigenvector (z • B).toLin' z (1 : M × N → ℂ) := by
    refine ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [Matrix.toLin'_apply, smul_mulVec, hfixed]
    · exact one_ne_zero
  have hz : z ∈ spectrum ℂ (z • B) := by
    rw [← Matrix.spectrum_toLin']
    exact (hasEigenvalue_of_hasEigenvector hv).mem_spectrum
  have hzNorm : 1 ≤ ‖z‖₊ := by
    have hpos : 0 ≤ 1 + μ := by linarith
    exact_mod_cast (show (1 : ℝ) ≤ ‖z‖ from by rw [show z = ↑(1 + μ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]; linarith)
  exact (by exact_mod_cast hzNorm : (1 : ENNReal) ≤ (‖z‖₊ : ENNReal)).trans
    (le_iSup_of_le z (le_iSup_of_le hz le_rfl))
