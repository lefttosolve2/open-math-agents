import OMAStatements.S_mo_384907

theorem OMA.solution : type_of% @OMA.S_mo_384907.main := by
  intro k _ _ G _ α hc _ a g hreg y hyb
  obtain ⟨b, hb⟩ : ∃ b : G, b = g * a * g⁻¹ := ⟨_, rfl⟩
  rw [← hb] at hyb ⊢
  obtain ⟨x, hx⟩ : ∃ x : G, x = g⁻¹ * y * g := ⟨_, rfl⟩
  have e1 : y * g = g * x := by
    rw [hx]
    group
  have e2 : b * g = g * a := by
    rw [hb]
    group
  have e3 : x * a = a * x := by
    rw [hx]
    calc g⁻¹ * y * g * a = g⁻¹ * (y * b) * g := by
          rw [hb]
          group
      _ = g⁻¹ * (b * y) * g := by rw [hyb]
      _ = a * (g⁻¹ * y * g) := by
          rw [hb]
          group
  have hxa : α x a = α a x := hreg x e3
  have C1 := hc g x a
  have C2 := hc y g a
  have C3 := hc y b g
  have C4 := hc g a x
  have C5 := hc b g x
  have C6 := hc b y g
  rw [e1] at C2
  rw [e2] at C3
  rw [← e3] at C4
  rw [e2] at C5
  rw [← hyb, e1] at C6
  have hYb : α y b = α y (g * a) * α b g * (α (y * b) g)⁻¹ := eq_mul_inv_of_mul_eq C3
  have hBy : α b y = α b (g * x) * α y g * (α (y * b) g)⁻¹ := eq_mul_inv_of_mul_eq C6
  have hD : α y (g * a) = α y g * α (g * x) a * (α g a)⁻¹ := eq_mul_inv_of_mul_eq C2.symm
  have hE : α b (g * x) = α b g * α (g * a) x * (α g x)⁻¹ := eq_mul_inv_of_mul_eq C5.symm
  have hA : α (g * x) a = (α g x)⁻¹ * (α g (x * a) * α x a) := eq_inv_mul_of_mul_eq C1
  have hB : α (g * a) x = (α g a)⁻¹ * (α g (x * a) * α a x) := eq_inv_mul_of_mul_eq C4
  rw [hYb, hBy, hD, hE, hA, hB, hxa]
  ac_rfl
