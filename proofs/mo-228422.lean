import OMAStatements.S_mo_228422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  have sq : ∀ (x : Circle) (g : G), (x ^ (α g : ℤ)) ^ (α g : ℤ) = x := by
    intro x g
    rcases Int.units_eq_one_or (α g) with hu | hu <;> simp [hu]
  constructor
  · rintro ⟨h1, h2, h3⟩
    let ρ : G →* Circle :=
      { toFun := fun g => χ g ^ (α g : ℤ)
        map_one' := by simp [h1]
        map_mul' := by
          intro g h
          simp only [map_mul, Units.val_mul, h3]
          rcases Int.units_eq_one_or (α g) with hu | hu <;>
            rcases Int.units_eq_one_or (α h) with hv | hv <;>
            simp [hu, hv, mul_comm] }
    refine ⟨ρ, fun g => ?_, fun ρ' hρ' => ?_⟩
    · show χ g = (χ g ^ (α g : ℤ)) ^ (α g : ℤ)
      rw [sq]
    · ext1 g
      show ρ' g = χ g ^ (α g : ℤ)
      rw [hρ' g, sq]
  · rintro ⟨ρ, hρ, -⟩
    refine ⟨by simp [hρ], fun g h => ?_, fun g h => ?_⟩
    · rw [hρ, hρ, map_mul, map_mul, mul_comm (ρ g), map_mul, map_mul, mul_comm (α g)]
    · rw [hρ, hρ, hρ, map_mul, map_mul]
      rcases Int.units_eq_one_or (α g) with hu | hu <;>
        rcases Int.units_eq_one_or (α h) with hv | hv <;>
        simp [hu, hv, mul_comm]
