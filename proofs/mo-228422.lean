import OMAStatements.S_mo_228422

namespace OMA.P_mo_228422

open OMA.S_mo_228422

theorem solution : ∀ (G : Type) [Group G] [Finite G] (α : G →* ℤˣ) (χ : G → Circle),
    (χ 1 = 1 ∧ (∀ g h, χ (g * h) = χ (h * g)) ∧
      ∀ g h, χ (g * h) = χ g ^ (α h : ℤ) * χ h ^ (α g : ℤ)) ↔
    ∃! ρ : G →* Circle, ∀ g, χ g = ρ g ^ (α g : ℤ) := by
  intro G _ _ α χ
  have hsq : ∀ s : ℤˣ, (s : ℤ) * (s : ℤ) = 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  have hzpow_inv : ∀ (z : Circle) (s : ℤˣ), (z ^ (s : ℤ)) ^ (s : ℤ) = z := fun z s => by
    rw [← zpow_mul, hsq s, zpow_one]
  constructor
  · rintro ⟨h1, -, hlaw⟩
    let ρ : G →* Circle := {
      toFun := fun g => χ g ^ (α g : ℤ)
      map_one' := by simp [h1]
      map_mul' := fun g h => by
        rw [hlaw g h, map_mul, Units.val_mul, mul_zpow, ← zpow_mul, ← zpow_mul]
        have h1' : (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α g : ℤ) := by
          calc (α h : ℤ) * ((α g : ℤ) * (α h : ℤ))
              = (α g : ℤ) * ((α h : ℤ) * (α h : ℤ)) := by ring
            _ = (α g : ℤ) * 1 := by rw [hsq]
            _ = (α g : ℤ) := mul_one _
        have h2' : (α g : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α h : ℤ) := by
          calc (α g : ℤ) * ((α g : ℤ) * (α h : ℤ))
              = ((α g : ℤ) * (α g : ℤ)) * (α h : ℤ) := by ring
            _ = 1 * (α h : ℤ) := by rw [hsq]
            _ = (α h : ℤ) := one_mul _
        rw [h1', h2']
    }
    refine ⟨ρ, fun g => (hzpow_inv (χ g) (α g)).symm, fun ρ' hρ' => ?_⟩
    refine MonoidHom.ext fun g => ?_
    have hg := hρ' g
    calc ρ' g = (ρ' g ^ (α g : ℤ)) ^ (α g : ℤ) := (hzpow_inv (ρ' g) (α g)).symm
      _ = χ g ^ (α g : ℤ) := by rw [← hg]
      _ = ρ g := rfl
  · rintro ⟨ρ, hρ, -⟩
    refine ⟨by simp [hρ 1], ?_, ?_⟩
    · intro g h
      rw [hρ (g * h), hρ (h * g), map_mul, map_mul, map_mul, map_mul,
        mul_comm (ρ g) (ρ h), mul_comm (α g) (α h)]
    · intro g h
      rw [hρ (g * h), hρ g, hρ h, map_mul, map_mul, Units.val_mul, mul_zpow,
        ← zpow_mul, ← zpow_mul, mul_comm (α h : ℤ) (α g : ℤ)]

end OMA.P_mo_228422

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := OMA.P_mo_228422.solution
