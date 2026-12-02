import OMAStatements.S_mo_482122
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

open Matrix OMA.S_mo_482122

namespace OMA.X_mo_482122

private theorem norm_unit (z : ℂ) : ‖z‖ = 1 ↔ z * star z = 1 := by
  have h : z * star z = (‖z‖ ^ 2 : ℝ) := by
    rw [Complex.star_def]
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' z
  constructor
  · intro hz
    rw [h,hz]
    simp
  · intro hz
    have hn : ‖z‖ ^ 2 = 1 := by exact_mod_cast h.symm.trans hz
    nlinarith [norm_nonneg z]

private theorem scale_unitary {n : ℕ} {w : Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hw : w ∈ Matrix.unitaryGroup (Fin n) ℂ) (hz : z * star z = 1) :
    z • w ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    hz, one_smul, Matrix.mem_unitaryGroup_iff.mp hw]

end OMA.X_mo_482122

open OMA.X_mo_482122

theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_,?_,?_,?_⟩
  · intro w z hw hz
    have h := (norm_unit z).mp hz
    exact scale_unitary hw.1 (by simpa [mul_comm] using h)
  · intro w w' z z'
    unfold ψ
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, star_mul, mul_comm (star z')]
  · intro U hU
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq U.det⁻¹ (by omega : 0 < n)
    have hd : U.det * star U.det = 1 := (Matrix.det_of_mem_unitary hU).2
    have hdet : ‖U.det‖ = 1 := (norm_unit _).mpr hd
    have hzn : ‖z‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg z) zero_le_one (by omega : n ≠ 0)).mp
      rw [← norm_pow, hz, norm_inv, hdet, inv_one, one_pow]
    have hs := (norm_unit z).mp hzn
    refine ⟨z • U,z,⟨scale_unitary hU hs,?_⟩,hzn,?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, hz, inv_mul_cancel₀]
      exact fun he => by simp [he] at hd
    · unfold ψ
      rw [smul_smul, mul_comm, hs, one_smul]
  · intro w z hw hz
    have h := (norm_unit z).mp hz
    constructor
    · intro he
      have hw' : w = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        have hh := congrArg (fun a : Matrix (Fin n) (Fin n) ℂ => z • a) he
        simpa only [ψ, smul_smul, h, one_smul] using hh
      refine ⟨?_,hw'⟩
      have hd := hw.2
      rw [hw', Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
      exact hd
    · rintro ⟨_,rfl⟩
      unfold ψ
      rw [smul_smul, mul_comm, h, one_smul]
