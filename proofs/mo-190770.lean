import OMAStatements.S_mo_190770

open Equiv.Perm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  have cubed : ∀ g h : Equiv.Perm (Fin 3), (g * h * g⁻¹ * h⁻¹) ^ 3 = 1 := by decide
  refine ⟨fun g h ho => ?_, fun σ => ?_⟩
  · have hd := orderOf_dvd_of_pow_eq_one (cubed g h)
    rw [ho] at hd
    exact (by decide : ¬ (2 : ℕ) ∣ 3) hd
  · have reverse : ∀ σ : Equiv.Perm (Fin 3), sign σ = 1 →
        ∃ g h, σ = g * h * g⁻¹ * h⁻¹ := by decide
    refine ⟨?_, reverse σ⟩
    rintro ⟨g, h, rfl⟩
    simp only [map_mul, map_inv]
    rw [mul_right_comm (sign g) (sign h) ((sign g)⁻¹)]
    simp only [mul_inv_cancel, one_mul]
