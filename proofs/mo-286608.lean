import OMAStatements.S_mo_286608

/-!
# Proof for MathOverflow 286608

Shows that for every extremal eigenvalue `t` of a Hermitian matrix `A`, all nonzero
`t`-eigenvectors have equal-magnitude coordinates if and only if the normalized system
`A *ᵥ v = (t : ℂ) • v`, `v 0 = 1` has a unique solution whose entries all have norm `1`.
-/

open Matrix

/-- Characterization of extreme-eigenspace flatness via uniqueness and unit-norm coordinates
of the normalized eigenvector equation. -/
theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro n A hA t ht
  constructor
  · intro hflat
    obtain ⟨j, hj⟩ : ∃ j, hA.eigenvalues j = t := by
      rcases ht with h | h <;> exact h.1
    let u : Fin (n + 1) → ℂ := ⇑(hA.eigenvectorBasis j)
    have hu_ne : u ≠ 0 := by
      intro hzero
      have hnorm := (hA.eigenvectorBasis).orthonormal.1 j
      have hvec0 : hA.eigenvectorBasis j = 0 := by
        ext i
        exact congrFun hzero i
      rw [hvec0, norm_zero] at hnorm
      exact one_ne_zero hnorm.symm
    have hu_eig : A *ᵥ u = (t : ℂ) • u := by
      have h := hA.mulVec_eigenvectorBasis j
      rw [hj] at h
      simpa [u, RCLike.real_smul_eq_coe_smul] using h
    have hu_flat : OMA.S_mo_286608.Flat u := hflat u hu_ne hu_eig
    have hu0_ne : u 0 ≠ 0 := by
      intro h0
      apply hu_ne
      ext i
      have hi : ‖u i‖ = ‖u 0‖ := hu_flat i 0
      rw [h0, norm_zero, norm_eq_zero] at hi
      exact hi
    let v : Fin (n + 1) → ℂ := (u 0)⁻¹ • u
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · rw [mulVec_smul, hu_eig, smul_comm]
    · simp [v, hu0_ne]
    · intro i
      have hi : ‖u i‖ = ‖u 0‖ := hu_flat i 0
      simp only [v, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, hi]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0_ne)
    · intro w hw_eig hw0
      by_contra hne
      have hdiff_ne : w - v ≠ 0 := sub_ne_zero.mpr hne
      have hv_eig : A *ᵥ v = (t : ℂ) • v := by
        rw [mulVec_smul, hu_eig, smul_comm]
      have hdiff_eig : A *ᵥ (w - v) = (t : ℂ) • (w - v) := by
        rw [mulVec_sub, hw_eig, hv_eig, smul_sub]
      have hdiff_flat : OMA.S_mo_286608.Flat (w - v) := hflat (w - v) hdiff_ne hdiff_eig
      apply hdiff_ne
      ext i
      have hi := hdiff_flat i 0
      have h0 : (w - v) 0 = 0 := by simp [hw0, v, hu0_ne]
      rw [h0, norm_zero, norm_eq_zero] at hi
      exact hi
  · rintro ⟨v, hv_eig, hv0, hv_norm, huniq⟩ w hw_ne hw_eig
    by_cases hw0 : w 0 = 0
    · exfalso
      have hsum_eig : A *ᵥ (v + w) = (t : ℂ) • (v + w) := by
        rw [mulVec_add, hv_eig, hw_eig, smul_add]
      have hsum0 : (v + w) 0 = 1 := by simp [hv0, hw0]
      have hsum_eq : v + w = v := huniq (v + w) hsum_eig hsum0
      have hw_zero : w = 0 := by
        calc w = (v + w) - v := (add_sub_cancel_left v w).symm
          _ = v - v := by rw [hsum_eq]
          _ = 0 := sub_self v
      exact hw_ne hw_zero
    · have hscaled_eig : A *ᵥ ((w 0)⁻¹ • w) = (t : ℂ) • ((w 0)⁻¹ • w) := by
        rw [mulVec_smul, hw_eig, smul_comm]
      have hscaled0 : ((w 0)⁻¹ • w) 0 = 1 := by simp [hw0]
      have hscaled_eq : (w 0)⁻¹ • w = v := huniq ((w 0)⁻¹ • w) hscaled_eig hscaled0
      have hw_eq : w = (w 0) • v := by
        calc w = (w 0) • ((w 0)⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hw0, one_smul]
          _ = (w 0) • v := by rw [hscaled_eq]
      intro i j
      rw [hw_eq]
      simp [hv_norm i, hv_norm j]
