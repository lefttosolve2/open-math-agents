import OMAStatements.S_mo_292386

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hinj hadd g h hg1 hh1 hgg hhh
  have hneg : ∀ x : G, x ≠ 1 → x * x = 1 → (↑(ρ x) : Module.End K V) = -1 := by
    intro x hx1 hxx
    obtain ⟨c, k, hck⟩ := hadd x 1
    rw [map_one, Units.val_one] at hck
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hck
      exact eq_neg_of_add_eq_zero_left hck
    · exfalso
      have hsq : (↑(ρ x) : Module.End K V) * ↑(ρ x) = 1 := by
        rw [← Units.val_mul, ← map_mul, hxx, map_one, Units.val_one]
      have hprod : ((↑(ρ x) : Module.End K V) - 1) * ((↑(ρ x) : Module.End K V) + 1) = 0 := by
        simp only [mul_add, sub_mul, one_mul, mul_one, hsq]
        abel
      rw [hck, mul_smul_comm] at hprod
      have hzero : ((↑(ρ x) : Module.End K V) - 1) * ↑(ρ k) = 0 := by
        have h1 := congrArg (fun T : Module.End K V => c⁻¹ • T) hprod
        simpa [smul_smul, inv_mul_cancel₀ hc] using h1
      have hzero' : ((↑(ρ x) : Module.End K V) - 1) = 0 := by
        calc (↑(ρ x) : Module.End K V) - 1
            = ((↑(ρ x) : Module.End K V) - 1) * 1 := (mul_one _).symm
          _ = ((↑(ρ x) : Module.End K V) - 1) * (↑(ρ k) * ↑(ρ k)⁻¹) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = (((↑(ρ x) : Module.End K V) - 1) * ↑(ρ k)) * ↑(ρ k)⁻¹ := (mul_assoc _ _ _).symm
          _ = 0 := by rw [hzero, zero_mul]
      have hxeq : (↑(ρ x) : Module.End K V) = ↑(ρ 1) := by
        rw [map_one, Units.val_one]
        exact sub_eq_zero.mp hzero'
      exact hx1 (hinj (Units.ext hxeq))
  have hge := hneg g hg1 hgg
  have hhe := hneg h hh1 hhh
  exact hinj (Units.ext (hge.trans hhe.symm))
