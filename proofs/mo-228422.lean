import OMAStatements.S_mo_228422

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  let a : G → ℤ := fun g => (α g : ℤ)
  have a_one : a 1 = 1 := by simp [a]
  have a_mul (g h : G) : a (g * h) = a g * a h := by simp [a]
  have a_square (g : G) : a g * a g = 1 := by
    change (α g : ℤ) * (α g : ℤ) = 1
    rcases Int.units_eq_one_or (α g) with hs | hs <;> simp [hs]
  have twist_twice (g : G) (z : Circle) : (z ^ a g) ^ a g = z := by
    rw [← zpow_mul, a_square, zpow_one]
  constructor
  · rintro ⟨h_one, _, h_mul⟩
    let ρ : G →* Circle :=
      { toFun := fun g => χ g ^ a g
        map_one' := by
          change χ 1 ^ a 1 = 1
          rw [h_one, a_one, zpow_one]
        map_mul' := by
          intro g h
          rw [h_mul g h, mul_zpow, ← zpow_mul, ← zpow_mul, a_mul]
          have left_exp : a h * (a g * a h) = a g := by
            calc
              a h * (a g * a h) = a g * (a h * a h) := by ac_rfl
              _ = a g := by rw [a_square, mul_one]
          have right_exp : a g * (a g * a h) = a h := by
            rw [← mul_assoc, a_square, one_mul]
          rw [left_exp, right_exp] }
    refine ⟨ρ, fun g => (twist_twice g (χ g)).symm, ?_⟩
    intro σ hσ
    apply MonoidHom.ext
    intro g
    change σ g = χ g ^ a g
    rw [hσ g]
    exact (twist_twice g (σ g)).symm
  · rintro ⟨ρ, hρ, _⟩
    change (∀ g : G, χ g = ρ g ^ a g) at hρ
    refine ⟨?_, ?_, ?_⟩
    · rw [hρ 1, map_one, a_one, zpow_one]
    · intro g h
      simp only [hρ, map_mul, a_mul]
      rw [mul_comm (ρ g) (ρ h), mul_comm (a g) (a h)]
    · intro g h
      change χ (g * h) = χ g ^ a h * χ h ^ a g
      calc
        χ (g * h) = (ρ g * ρ h) ^ (a g * a h) := by rw [hρ, map_mul, a_mul]
        _ = χ g ^ a h * χ h ^ a g := by
          rw [mul_zpow, zpow_mul (ρ g), zpow_mul' (ρ h), ← hρ g, ← hρ h]
