import OMAStatements.S_mo_443809

namespace OMA.P_mo_443809

open OMA.S_mo_443809

theorem disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro hmain
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hAunit : IsUnit A := by
    refine ⟨⟨A, A, ?_, ?_⟩, rfl⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two])
  obtain ⟨c, hc⟩ := hmain 2 A hAunit
  have hmem1 : (1 - c) ∈ spectrum ℂ (1 - c • A) := by
    rw [spectrum.mem_iff]
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    have hmul : ((1 - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 - c • A)) * u.inv = 1 := by
      rw [Algebra.algebraMap_eq_smul_one] at hu
      rw [← hu]
      exact u.val_inv
    have h00 := congr_fun (congr_fun hmul 0) 0
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hmem2 : (1 + c) ∈ spectrum ℂ (1 - c • A) := by
    rw [spectrum.mem_iff]
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    have hmul : ((1 + c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 - c • A)) * u.inv = 1 := by
      rw [Algebra.algebraMap_eq_smul_one] at hu
      rw [← hu]
      exact u.val_inv
    have h11 := congr_fun (congr_fun hmul 1) 1
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h11
  have h1 := hc (1 - c) hmem1
  have h2 := hc (1 + c) hmem2
  have htri : ‖(1 - c) + (1 + c)‖ ≤ ‖1 - c‖ + ‖1 + c‖ := norm_add_le _ _
  have h2eq : (1 - c) + (1 + c) = (2 : ℂ) := by ring
  rw [h2eq, Complex.norm_ofNat] at htri
  linarith

end OMA.P_mo_443809

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) :=
  OMA.P_mo_443809.disproof
