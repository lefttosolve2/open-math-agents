import OMAStatements.S_mo_228422

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  have zpow_sign_twice (x : Circle) (u : ℤˣ) : (x ^ (u : ℤ)) ^ (u : ℤ) = x := by
    rw [← zpow_mul, Int.units_coe_mul_self, zpow_one]
  have zpow_sign_product (x y : Circle) (u v : ℤˣ) :
      (x ^ (u : ℤ) * y ^ (v : ℤ)) ^ ((u * v : ℤˣ) : ℤ) =
        x ^ (v : ℤ) * y ^ (u : ℤ) := by
    rw [Units.val_mul, mul_zpow, ← zpow_mul, ← zpow_mul]
    rw [← mul_assoc, Int.units_coe_mul_self, one_mul]
    rw [mul_comm (u : ℤ) (v : ℤ), ← mul_assoc, Int.units_coe_mul_self, one_mul]
  constructor
  · rintro ⟨h₁, _, hmul⟩
    let ρ : G →* Circle :=
      { toFun := fun g => χ g ^ (α g : ℤ)
        map_one' := by rw [h₁, one_zpow]
        map_mul' := fun g h => by
          rw [hmul, α.map_mul, mul_comm (α g) (α h), zpow_sign_product] }
    refine ⟨ρ, ?_, ?_⟩
    · intro g
      exact (zpow_sign_twice (χ g) (α g)).symm
    · intro σ hσ
      apply MonoidHom.ext
      intro g
      change σ g = χ g ^ (α g : ℤ)
      rw [hσ g, zpow_sign_twice]
  · rintro ⟨ρ, hχ, _⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hχ 1, ρ.map_one, one_zpow]
    · intro g h
      rw [hχ (g * h), hχ (h * g), ρ.map_mul, ρ.map_mul, α.map_mul, α.map_mul,
        mul_comm (ρ g) (ρ h), mul_comm (α g) (α h)]
    · intro g h
      rw [hχ (g * h), ρ.map_mul, α.map_mul, hχ g, hχ h,
        Units.val_mul, mul_zpow, zpow_mul (ρ g), zpow_mul' (ρ h)]
