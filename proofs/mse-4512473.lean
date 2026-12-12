import OMAStatements.S_mse_4512473
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4512473.main := by
  intro G _ H K x y e
  have aux : ∀ (H K : Subgroup G) (x y : G), (∀ g : G, (∃ h ∈ H, g = x * h) ↔ (∃ k ∈ K, g = y * k)) → H ≤ K := by
    intro H K x y e h hh
    obtain ⟨k1, hk1, e1⟩ := (e x).mp ⟨1, H.one_mem, (mul_one x).symm⟩
    obtain ⟨k2, hk2, e2⟩ := (e (x * h)).mp ⟨h, hh, rfl⟩
    have hk : h = k1⁻¹ * k2 := by
      calc h = x⁻¹ * (x * h) := by group
        _ = (y * k1)⁻¹ * (y * k2) := by rw [← e1, ← e2]
        _ = k1⁻¹ * k2 := by group
    rw [hk]
    exact K.mul_mem (K.inv_mem hk1) hk2
  exact le_antisymm (aux H K x y e) (aux K H y x (fun g => (e g).symm))
