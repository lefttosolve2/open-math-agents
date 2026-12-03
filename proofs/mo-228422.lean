import OMAStatements.S_mo_228422
import Mathlib

theorem OMA.sq_units (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  have hs : ∀ g, (α g : ℤ) * (α g : ℤ) = 1 := fun g => OMA.sq_units (α g)
  have ha : ∀ g h, (α (g * h) : ℤ) = (α g : ℤ) * (α h : ℤ) := by
    intro g h; simp [map_mul, Units.val_mul]
  constructor
  · rintro ⟨h1, -, hm⟩
    let ρ : G →* Circle := MonoidHom.mk' (fun g => χ g ^ (α g : ℤ)) (by
      intro g h
      show χ (g * h) ^ (α (g * h) : ℤ) = χ g ^ (α g : ℤ) * χ h ^ (α h : ℤ)
      rw [hm, ha, mul_zpow, ← zpow_mul, ← zpow_mul]
      have e1 : (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α g : ℤ) := by
        calc (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α g : ℤ) * ((α h : ℤ) * (α h : ℤ)) := by ring
          _ = _ := by rw [hs, mul_one]
      have e2 : (α g : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α h : ℤ) := by
        rw [← mul_assoc, hs, one_mul]
      rw [e1, e2])
    refine ⟨ρ, ?_, ?_⟩
    · intro g
      show χ g = (χ g ^ (α g : ℤ)) ^ (α g : ℤ)
      rw [← zpow_mul, hs, zpow_one]
    · intro ρ' hρ'
      refine MonoidHom.ext (fun g => ?_)
      show ρ' g = χ g ^ (α g : ℤ)
      rw [hρ' g, ← zpow_mul, hs, zpow_one]
  · rintro ⟨ρ, hρ, -⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hρ 1]; simp
    · intro g h
      rw [hρ, hρ, ha, ha, map_mul, map_mul, mul_comm (ρ g), mul_comm (α g : ℤ)]
    · intro g h
      rw [hρ, hρ g, hρ h, ha, map_mul, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (α g : ℤ) (α h : ℤ)]
