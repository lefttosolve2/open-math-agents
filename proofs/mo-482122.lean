import OMAStatements.S_mo_482122
import Mathlib
open OMA.S_mo_482122

lemma normsq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

lemma normsq_one' {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]; exact normsq_one hz

theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    have hu := hw.1
    rw [Matrix.mem_unitaryGroup_iff] at hu ⊢
    unfold ψ
    rw [star_smul, smul_mul_smul_comm, hu, star_star, normsq_one hz, one_smul]
  · intro w w' z z'
    unfold ψ
    rw [star_mul', smul_mul_smul_comm]
  · intro U hU
    have hd : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (star U.det) (by omega : 0 < n)
    have hzn : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_star, hd]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
    refine ⟨z • U, z, ⟨?_, ?_⟩, hzn, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
      rw [star_smul, smul_mul_smul_comm, hU, normsq_one' hzn, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, hz]; exact normsq_one hd
    · unfold ψ; rw [smul_smul, normsq_one hzn, one_smul]
  · intro w z hw hz
    unfold ψ
    constructor
    · intro h
      have hw' : w = z • 1 := by
        rw [← h, smul_smul, normsq_one' hz, one_smul]
      refine ⟨?_, hw'⟩
      have := hw.2
      rw [hw', Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at this
      exact this
    · rintro ⟨-, rfl⟩
      rw [smul_smul, normsq_one hz, one_smul]
