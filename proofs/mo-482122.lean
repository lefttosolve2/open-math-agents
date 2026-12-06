import OMAStatements.S_mo_482122
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.P_mo_482122

open OMA.S_mo_482122

private lemma complex_mul_star_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

private lemma complex_star_mul_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]
  exact complex_mul_star_of_norm_one hz

private lemma smul_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    c • U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose,
    smul_mul_assoc, mul_smul_comm, smul_smul, hU, complex_mul_star_of_norm_one hc, one_smul]

/-- Algebraic covering homomorphism `ψ : SU(n) × U(1) → U(n)`, `(w, z) ↦ z̄ · w`: well-definedness,
multiplicativity, surjectivity, and kernel characterization `ψ(w, z) = 1 ↔ z^n = 1 ∧ w = z • 1`. -/
theorem solution_main : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    exact smul_mem_unitaryGroup hw.1 (by simpa [Complex.star_def, Complex.norm_conj] using hz)
  · intro w w' z z'
    dsimp [ψ]
    rw [map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  · intro U hU
    have hdetU : U.det ∈ unitary ℂ := Matrix.det_of_mem_unitary hU
    have hdet_mul : U.det * star U.det = 1 := hdetU.2
    have hdet_sq : ‖U.det‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hdet_mul
      rw [Complex.star_def, Complex.mul_conj] at hre
      simpa using hre
    have hdet_norm : ‖U.det‖ = 1 := by nlinarith [norm_nonneg U.det]
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq U.det (Nat.succ_le_iff.mp hn)
    have hζ_norm : ‖ζ‖ = 1 := by
      have hpow : ‖ζ‖ ^ n = 1 := by
        rw [← norm_pow, hζ, hdet_norm]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega)).mp hpow
    have hstar_norm : ‖star ζ‖ = 1 := by
      simpa [Complex.star_def, Complex.norm_conj] using hζ_norm
    refine ⟨star ζ • U, star ζ, ⟨smul_mem_unitaryGroup hU hstar_norm, ?_⟩, hstar_norm, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, ← star_pow, hζ]
      exact complex_star_mul_of_norm_one hdet_norm
    · dsimp [ψ]
      rw [← Complex.star_def, star_star, smul_smul, complex_mul_star_of_norm_one hζ_norm, one_smul]
  · intro w z hw hz
    constructor
    · intro hψ
      have hw_eq : w = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        calc w = (z * star z) • w := by rw [complex_mul_star_of_norm_one hz, one_smul]
          _ = z • ψ w z := by dsimp [ψ]; rw [smul_smul]
          _ = z • 1 := by rw [hψ]
      have hzn : z ^ n = 1 := by
        have hd := congrArg Matrix.det hw_eq
        rw [hw.2, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
        exact hd.symm
      exact ⟨hzn, hw_eq⟩
    · rintro ⟨_, hw_eq⟩
      dsimp [ψ]
      rw [hw_eq, smul_smul, ← Complex.star_def, complex_star_mul_of_norm_one hz, one_smul]

end OMA.P_mo_482122

theorem OMA.solution : type_of% @OMA.S_mo_482122.main :=
  OMA.P_mo_482122.solution_main
