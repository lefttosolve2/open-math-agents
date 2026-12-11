import OMAReductions.R_wpc_generalized_ramanujan_R2

-- Credit: @bigdegenenergy

open OMA.S_wpc_generalized_ramanujan OMA.R_wpc_generalized_ramanujan_R2

theorem OMA.solution : OMA.R_wpc_generalized_ramanujan_R2.H1 := by
  intro n q hn c A hpoly hdet m z hm hpow α hα
  haveI : NeZero n := ⟨by omega⟩
  have hdet_pow : ‖z‖ ^ n = 1 := by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => ‖M.det‖) hpow
    simpa [Matrix.det_pow, Matrix.det_smul, norm_pow, hdet] using h1.symm
  have hz : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (NeZero.ne n)).mp hdet_pow
  have hroot : A.charpoly.IsRoot α := (hpoly α).symm.trans hα
  have hspec : α ^ m ∈ spectrum ℂ (A ^ m) :=
    spectrum.pow_mem_pow A m (Matrix.mem_spectrum_of_isRoot_charpoly hroot)
  rw [hpow, ← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq] at hspec
  have hval : α ^ m = z := hspec
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg α) (Nat.ne_of_gt hm)).mp
  simpa [norm_pow, hz] using congrArg norm hval
