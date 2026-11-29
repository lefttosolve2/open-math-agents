import OMAStatements.S_mo_476080

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_476080

open Matrix

theorem disproof_proof : ¬ (type_of% @OMA.S_mo_476080.main) := by
  intro hall
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let g : SpecialLinearGroup (Fin 2) ℤ_[2] :=
    ⟨!![(2 : ℤ_[2]), -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  let nQ : SpecialLinearGroup (Fin 2) ℚ_[2] :=
    ⟨!![(1 : ℚ_[2]), 0; (2 : ℚ_[2])⁻¹, 1], by simp [Matrix.det_fin_two]⟩
  let bQ : SpecialLinearGroup (Fin 2) ℚ_[2] :=
    ⟨!![(2 : ℚ_[2]), -1; 0, (2 : ℚ_[2])⁻¹], by simp [Matrix.det_fin_two]⟩
  have hQ : ∃ n ∈ Nminus ℚ_[2], ∃ b ∈ Borel ℚ_[2],
      SpecialLinearGroup.map PadicInt.Coe.ringHom g = n * b := by
    refine ⟨nQ, ⟨rfl, rfl, rfl⟩, bQ, rfl, ?_⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change ((SpecialLinearGroup.map PadicInt.Coe.ringHom g : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j) =
      ((nQ * bQ : SpecialLinearGroup (Fin 2) ℚ_[2]) : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j
    rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    fin_cases i <;> fin_cases j <;>
      simp [g, nQ, bQ, Matrix.mul_apply, Fin.sum_univ_two]
    exact map_ofNat PadicInt.Coe.ringHom 2
  have hZ := (hall 2 g).mp hQ
  rcases hZ with ⟨n, hn, b, hb, hgb⟩
  have hg00 : (g : Matrix (Fin 2) (Fin 2) ℤ_[2]) 0 0 = 2 := rfl
  have hmul00 : ((n * b : SpecialLinearGroup (Fin 2) ℤ_[2]) : Matrix (Fin 2) (Fin 2) ℤ_[2]) 0 0 =
      b 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hn.1, hn.2.1]
  have hb00 : b 0 0 = 2 := by
    rw [← hmul00, ← hgb, hg00]
  have hdet : (b : Matrix (Fin 2) (Fin 2) ℤ_[2]).det = 1 := b.prop
  rw [Matrix.det_fin_two] at hdet
  have h10 : b 1 0 = 0 := hb
  rw [hb00, h10, mul_zero, sub_zero] at hdet
  have hnorm := congrArg (fun x : ℤ_[2] => ‖x‖) hdet
  rw [norm_mul, norm_one] at hnorm
  have hnorm2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [PadicInt.norm_def]
    have h2 : ((2 : ℤ_[2]) : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) := by
      change PadicInt.Coe.ringHom (2 : ℤ_[2]) = ((2 : ℕ) : ℚ_[2])
      rw [map_ofNat]
      norm_num
    rw [h2, Padic.norm_p]
    norm_num
  have hle : ‖b 1 1‖ ≤ 1 := PadicInt.norm_le_one (b 1 1)
  have hnonneg : 0 ≤ ‖b 1 1‖ := norm_nonneg _
  rw [hnorm2] at hnorm
  linarith

end OMA.S_mo_476080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476080.main) :=
  OMA.S_mo_476080.disproof_proof
