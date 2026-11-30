import OMAStatements.S_mo_482122
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic

-- Problem: ψ(w, z) = z̄ w from SU(n) × U(1) onto U(n) (MathOverflow 482122)
-- Proof: z̄ z = 1, so z̄ w is unitary and ψ is multiplicative. For U unitary pick z with
-- zⁿ = conj (det U); then w = z U has determinant 1 and ψ(w, z) = U. If z̄ w = 1 then
-- w = z • 1 and 1 = det w = zⁿ.

namespace OMA.P482122

theorem conj_mul_self {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz]
  simp

theorem unitary_smul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (hc : star c * c = 1)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : c • U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [star_smul, smul_mul_smul_comm, hU, mul_comm, hc, one_smul]

end OMA.P482122

open OMA.S_mo_482122 OMA.P482122 in
theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    have hc : star (star z) * star z = 1 := by
      rw [star_star, mul_comm]
      exact conj_mul_self hz
    exact unitary_smul hc hw.1
  · intro w w' z z'
    unfold ψ
    rw [smul_mul_smul_comm, star_mul, mul_comm (star z')]
  · intro U hU
    set d := U.det with hd
    have hdu : star d * d = 1 := Unitary.star_mul_self_of_mem (Matrix.det_of_mem_unitary hU)
    have hdn : ‖d‖ = 1 := by
      have h1 : ((‖d‖ : ℂ)) ^ 2 = 1 := by
        rw [← Complex.conj_mul', ← Complex.star_def, hdu]
      have h2 : ‖d‖ ^ 2 = 1 := by exact_mod_cast h1
      have := norm_nonneg d
      nlinarith
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (star d) (by omega : 0 < n)
    have hzn : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_star, hdn]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).1 h1
    have hzz := conj_mul_self hzn
    refine ⟨z • U, z, ⟨unitary_smul ?_ hU, ?_⟩, hzn, ?_⟩
    · exact hzz
    · rw [Matrix.det_smul, Fintype.card_fin, hz, ← hd, hdu]
    · unfold ψ
      rw [smul_smul, hzz, one_smul]
  · intro w z hw hz
    have hzz := conj_mul_self hz
    have hzz' : z * star z = 1 := by rw [mul_comm]; exact hzz
    unfold ψ
    constructor
    · intro h
      have hw' : w = z • 1 := by
        have := congrArg (fun A => z • A) h
        simp only [smul_smul, hzz', one_smul] at this
        exact this
      refine ⟨?_, hw'⟩
      have hdet := hw.2
      rw [hw', Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
      exact hdet
    · rintro ⟨-, rfl⟩
      rw [smul_smul, hzz, one_smul]
