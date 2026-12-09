import OMAStatements.S_mo_228422

/-! The signs satisfy `α g * α g = 1`, so `χ = ρ ^ α` can be inverted pointwise: `ρ = χ ^ α`. The two-sign
law for `χ` is exactly multiplicativity of `χ ^ α`. This is an elementary identity (neither finiteness of
`G` nor the class-function hypothesis is needed for the forward direction), and it answers exactly the
formal statement; no degenerate case is used. -/

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  have sq : ∀ g : G, (α g : ℤ) * (α g : ℤ) = 1 := by
    intro g
    rcases Int.units_eq_one_or (α g) with h | h <;> simp [h]
  have mul : ∀ g h : G, (α (g * h) : ℤ) = (α g : ℤ) * (α h : ℤ) := by
    intro g h
    rw [map_mul, Units.val_mul]
  have inv : ∀ (z : Circle) (g : G), (z ^ (α g : ℤ)) ^ (α g : ℤ) = z := by
    intro z g
    rw [← zpow_mul, sq, zpow_one]
  constructor
  · rintro ⟨h1, _, hlaw⟩
    have hm : ∀ g h : G, χ (g * h) ^ (α (g * h) : ℤ)
        = χ g ^ (α g : ℤ) * χ h ^ (α h : ℤ) := by
      intro g h
      rw [hlaw g h, mul_zpow, ← zpow_mul, ← zpow_mul, mul g h]
      have e1 : (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α g : ℤ) := by
        linear_combination (α g : ℤ) * sq h
      have e2 : (α g : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α h : ℤ) := by
        linear_combination (α h : ℤ) * sq g
      rw [e1, e2]
    let ρ : G →* Circle :=
      { toFun := fun g => χ g ^ (α g : ℤ)
        map_one' := by simp [h1]
        map_mul' := hm }
    refine ⟨ρ, fun g => (inv (χ g) g).symm, fun σ hσ => ?_⟩
    ext1 g
    change σ g = χ g ^ (α g : ℤ)
    rw [hσ g, inv]
  · rintro ⟨ρ, hρ, _⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hρ, map_one, one_zpow]
    · intro g h
      rw [hρ, hρ, mul g h, mul h g, map_mul, map_mul, mul_comm (ρ g), mul_comm (α g : ℤ)]
    · intro g h
      rw [hρ (g * h), hρ g, hρ h, mul g h, map_mul, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (α h : ℤ)]
