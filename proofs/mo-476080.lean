import OMAStatements.S_mo_476080

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476080.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let g : SpecialLinearGroup (Fin 2) ℤ_[2] :=
    ⟨!![2, 1; 1, 1], by norm_num [det_fin_two]⟩
  have hiff := hmain 2 g
  have hexQ : ∃ n ∈ OMA.S_mo_476080.Nminus ℚ_[2],
      ∃ b ∈ OMA.S_mo_476080.Borel ℚ_[2],
        SpecialLinearGroup.map PadicInt.Coe.ringHom g = n * b := by
    let n : SpecialLinearGroup (Fin 2) ℚ_[2] :=
      ⟨!![1, 0; (1 / 2 : ℚ_[2]), 1], by simp [det_fin_two]⟩
    let b : SpecialLinearGroup (Fin 2) ℚ_[2] :=
      ⟨!![(2 : ℚ_[2]), 1; 0, (1 / 2 : ℚ_[2])], by norm_num [det_fin_two]⟩
    refine ⟨n, ⟨rfl, rfl, rfl⟩, b, rfl, ?_⟩
    ext i j
    change ((g : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.Coe.ringHom) i j =
      ((n : Matrix (Fin 2) (Fin 2) ℚ_[2]) * (b : Matrix (Fin 2) (Fin 2) ℚ_[2])) i j
    fin_cases i <;> fin_cases j <;>
      simp [g, n, b, mul_apply, Fin.sum_univ_two, map_ofNat]
    norm_num
  obtain ⟨n, hn, b, hb, hgb⟩ := hiff.mp hexQ
  have hb00 : b 0 0 = 2 := by
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val hgb) 0) 0
    have hmul : ((n * b : SpecialLinearGroup (Fin 2) ℤ_[2]) : Matrix (Fin 2) (Fin 2) ℤ_[2]) 0 0 =
        n 0 0 * b 0 0 + n 0 1 * b 1 0 := by
      simp [mul_apply, Fin.sum_univ_two]
    rw [hmul, hn.1, hn.2.1, one_mul, zero_mul, add_zero] at h00
    simpa [g] using h00.symm
  have hdet : b 0 0 * b 1 1 - b 0 1 * b 1 0 = 1 := by
    have hd : det (b : Matrix (Fin 2) (Fin 2) ℤ_[2]) = 1 := b.2
    rwa [det_fin_two] at hd
  rw [hb00, hb, mul_zero, sub_zero] at hdet
  have hcoe : (2 : ℚ_[2]) * ((b 1 1 : ℤ_[2]) : ℚ_[2]) = 1 := by
    have hc := congr_arg PadicInt.Coe.ringHom hdet
    change (2 : ℚ_[2]) * ((b 1 1 : ℤ_[2]) : ℚ_[2]) = 1 at hc
    exact hc
  have hnorm_eq : ‖(2 : ℚ_[2])‖ * ‖((b 1 1 : ℤ_[2]) : ℚ_[2])‖ = 1 := by
    calc ‖(2 : ℚ_[2])‖ * ‖((b 1 1 : ℤ_[2]) : ℚ_[2])‖
        = ‖(2 : ℚ_[2]) * ((b 1 1 : ℤ_[2]) : ℚ_[2])‖ := (norm_mul _ _).symm
      _ = ‖(1 : ℚ_[2])‖ := by rw [hcoe]
      _ = 1 := norm_one
  have h2 : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
    simpa using Padic.norm_p (p := 2)
  have hle : ‖((b 1 1 : ℤ_[2]) : ℚ_[2])‖ ≤ 1 := PadicInt.norm_le_one (b 1 1)
  rw [h2] at hnorm_eq
  linarith
