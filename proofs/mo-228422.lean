import OMAStatements.S_mo_228422
import Mathlib

/-!
Since every unit u of the integers satisfies u * u = 1, raising to the power u is an involution
on the circle. Given the law, rho g := chi g ^ alpha g is a homomorphism, and it is the unique
one with chi g = rho g ^ alpha g. Conversely such a rho gives the law by expanding powers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  have hu : ∀ u : ℤˣ, (u : ℤ) * (u : ℤ) = 1 := by
    intro u
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have key : ∀ (u : ℤˣ) (z : Circle), (z ^ (u : ℤ)) ^ (u : ℤ) = z := by
    intro u z
    rw [← zpow_mul, hu, zpow_one]
  constructor
  · rintro ⟨h1, -, hm⟩
    let ρ : G →* Circle :=
      { toFun := fun g => χ g ^ (α g : ℤ)
        map_one' := by simp only [h1, one_zpow]
        map_mul' := by
          intro g h
          simp only [map_mul, Units.val_mul]
          rw [hm, mul_zpow, ← zpow_mul, ← zpow_mul]
          have e1 : (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) = α g := by
            linear_combination (α g : ℤ) * hu (α h)
          have e2 : (α g : ℤ) * ((α g : ℤ) * (α h : ℤ)) = α h := by
            linear_combination (α h : ℤ) * hu (α g)
          rw [e1, e2] }
    refine ⟨ρ, fun g => ?_, ?_⟩
    · show χ g = (χ g ^ (α g : ℤ)) ^ (α g : ℤ)
      exact (key (α g) (χ g)).symm
    · intro ρ' hρ'
      refine MonoidHom.ext fun g => ?_
      show ρ' g = χ g ^ (α g : ℤ)
      rw [hρ' g, key]
  · rintro ⟨ρ, hρ, -⟩
    have hm : ∀ g h, χ (g * h) = χ g ^ (α h : ℤ) * χ h ^ (α g : ℤ) := by
      intro g h
      rw [hρ, hρ, hρ, map_mul, map_mul, Units.val_mul, mul_zpow, ← zpow_mul, ← zpow_mul,
        mul_comm (α g : ℤ) (α h : ℤ)]
    refine ⟨?_, ?_, hm⟩
    · rw [hρ, map_one, one_zpow]
    · intro g h
      rw [hm, hm, mul_comm]
