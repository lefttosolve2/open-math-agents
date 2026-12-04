import OMAStatements.S_mo_482122
import Mathlib

theorem OMA.hzz_482122 (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz]
  simp

theorem OMA.unitary_smul_482122 {n : ℕ} (w : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hw : w ∈ Matrix.unitaryGroup (Fin n) ℂ) (hz : ‖z‖ = 1) :
    star z • w ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hw ⊢
  rw [star_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw,
    OMA.hzz_482122 z hz, one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    have hw' : w ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ w.det = 1 := hw
    exact OMA.unitary_smul_482122 w z hw'.1 hz
  · intro w w' z z'
    simp only [OMA.S_mo_482122.ψ]
    rw [star_mul', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · intro U hU
    have hd : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hcn : Complex.exp (((Complex.arg U.det / n : ℝ) : ℂ) * Complex.I) ^ n = U.det := by
      rw [← Complex.exp_nat_mul]
      have h1 : (n : ℂ) * (((Complex.arg U.det / n : ℝ) : ℂ) * Complex.I)
          = (Complex.arg U.det : ℂ) * Complex.I := by
        push_cast
        field_simp
      rw [h1]
      have h2 := Complex.norm_mul_exp_arg_mul_I U.det
      rw [hd] at h2
      simpa using h2
    have hcnorm : ‖Complex.exp (((Complex.arg U.det / n : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    generalize Complex.exp (((Complex.arg U.det / n : ℝ) : ℂ) * Complex.I) = c at hcn hcnorm
    have hsc : ‖star c‖ = 1 := by rw [norm_star]; exact hcnorm
    have hcc : star c * c = 1 := OMA.hzz_482122 c hcnorm
    refine ⟨star c • U, star c, ⟨OMA.unitary_smul_482122 U c hU hcnorm, ?_⟩, hsc, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, ← hcn, ← mul_pow, hcc, one_pow]
    · simp only [OMA.S_mo_482122.ψ]
      rw [star_star, smul_smul, mul_comm, hcc, one_smul]
  · intro w z hw hz
    have hw2 : w ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ w.det = 1 := hw
    simp only [OMA.S_mo_482122.ψ]
    have hzz := OMA.hzz_482122 z hz
    constructor
    · intro h
      have hw' : w = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [← h, smul_smul, mul_comm, hzz, one_smul]
      refine ⟨?_, hw'⟩
      have hdet := hw2.2
      rw [hw', Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
      exact hdet
    · rintro ⟨_, h⟩
      rw [h, smul_smul, hzz, one_smul]
