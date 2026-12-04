import OMAStatements.S_mo_302741

namespace OMA.X_mo_302741

open Matrix

private theorem norm_one_of_pow {x y : ℂ} {n : ℕ} (hn : 0 < n)
    (hpow : x ^ n = y) (hy : ‖y‖ = 1) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp (by simpa [norm_pow, hy] using congrArg norm hpow)

private theorem scale_unitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hu : Uᴴ * U = 1) (c : ℂ) (hc : ‖c‖ = 1) :
    (c • U)ᴴ * (c • U) = 1 := by
  have hcc : star c * c = 1 := by simpa [hc] using Complex.conj_mul' c
  rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hcc, hu, one_smul]

private theorem scale_congruence {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    (c • U) * A * (c • U)ᵀ = c ^ 2 • (U * A * Uᵀ) := by
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]

end OMA.X_mo_302741

open Matrix OMA.X_mo_302741 in
theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by
  intro n k hn hk A
  constructor
  · rintro ⟨U, d, hU, hd, hdiag⟩ ζ hζ
    have hUdet : ‖U.det‖ = 1 := by
      have h := congrArg Matrix.det hU
      rw [det_mul, det_conjTranspose, det_one] at h
      have h' := congrArg norm h
      rw [norm_mul, norm_star, norm_one, ← pow_two] at h'
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp h'
    have hUne : U.det ≠ 0 := by
      intro h
      simp [h] at hUdet
    have hζnorm : ‖ζ‖ = 1 := norm_one_of_pow hk hζ (norm_one : ‖(1 : ℂ)‖ = 1)
    obtain ⟨c, hpow⟩ := IsAlgClosed.exists_pow_nat_eq (ζ / U.det) hn
    have hc : ‖c‖ = 1 := norm_one_of_pow hn hpow (by simp [norm_div, hζnorm, hUdet])
    let W := c • U
    have hWdet : W.det = ζ := by
      change (c • U).det = ζ
      rw [det_smul, Fintype.card_fin, hpow, div_mul_cancel₀ _ hUne]
    have hcongr : W * A * Wᵀ = c ^ 2 • diagonal (fun i => (d i : ℂ)) :=
      (scale_congruence U A c).trans (congrArg (fun M => c ^ 2 • M) hdiag)
    refine ⟨W, d, c ^ 2, scale_unitary U hU c hc, hWdet, hd, by simp [norm_pow, hc], hcongr, ?_⟩
    have h := congrArg Matrix.det hcongr
    rw [det_mul, det_mul, det_transpose, hWdet, det_smul, Fintype.card_fin] at h
    rw [← h]
    ring
  · intro h
    obtain ⟨W, d, phase, hW, _, hd, hp, hdiag, _⟩ := h 1 (one_pow k)
    have hpne : phase ≠ 0 := by
      intro h
      simp [h] at hp
    obtain ⟨c, hpow⟩ := IsAlgClosed.exists_pow_nat_eq phase⁻¹ (n := 2) (by decide)
    have hc : ‖c‖ = 1 := norm_one_of_pow (by decide : 0 < (2 : ℕ)) hpow (by simp [hp])
    refine ⟨c • W, d, scale_unitary W hW c hc, hd, ?_⟩
    rw [scale_congruence, hdiag, hpow, smul_smul, inv_mul_cancel₀ hpne, one_smul]
