import OMAStatements.S_mo_482122
import Mathlib

open OMA.S_mo_482122

lemma opus54_star_mul_self (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz]; simp

lemma opus54_mul_star_self (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]; exact opus54_star_mul_self z hz

lemma opus54_unitary_smul {n : ℕ} (w : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (hw : w ∈ Matrix.unitaryGroup (Fin n) ℂ) (hc : ‖c‖ = 1) :
    c • w ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hw ⊢
  rw [star_smul, smul_mul_smul_comm, hw, opus54_mul_star_self c hc, one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    exact opus54_unitary_smul w (star z) hw.1 (by rw [Complex.star_def, Complex.norm_conj]; exact hz)
  · intro w w' z z'
    simp only [ψ]
    rw [smul_mul_smul_comm, star_mul, mul_comm (star z')]
  · intro U hU
    have hd : Matrix.det U ∈ unitary ℂ := Matrix.det_of_mem_unitary hU
    have hdn : ‖Matrix.det U‖ = 1 := by
      have := Unitary.mem_iff_star_mul_self.mp hd
      rw [Complex.star_def, Complex.conj_mul'] at this
      have h2 : ‖Matrix.det U‖ ^ 2 = 1 := by exact_mod_cast this
      have h0 := norm_nonneg (Matrix.det U)
      nlinarith
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (Matrix.det U) (by omega : 0 < n)
    have hcn : ‖c‖ = 1 := by
      have : ‖c‖ ^ n = 1 := by rw [← norm_pow, hc, hdn]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by omega)).mp this
    have hc0 : c ≠ 0 := by
      intro h; rw [h, norm_zero] at hcn; exact zero_ne_one hcn
    refine ⟨c⁻¹ • U, star c, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact opus54_unitary_smul U c⁻¹ hU (by rw [norm_inv, hcn, inv_one])
    · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hc, inv_mul_cancel₀]
      intro h; rw [h, norm_zero] at hdn; exact zero_ne_one hdn
    · rw [Complex.star_def, Complex.norm_conj]; exact hcn
    · simp only [ψ, star_star, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  · intro w z hw hz
    constructor
    · intro h
      simp only [ψ] at h
      have hwz : w = z • 1 := by
        have := congrArg (fun M => z • M) h
        simp only [smul_smul, opus54_mul_star_self z hz, one_smul] at this
        exact this
      refine ⟨?_, hwz⟩
      have := hw.2
      rw [hwz, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at this
      exact this
    · rintro ⟨_, hwz⟩
      simp only [ψ, hwz, smul_smul, opus54_star_mul_self z hz, one_smul]
