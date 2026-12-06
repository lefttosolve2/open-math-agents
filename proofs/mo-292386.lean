import OMAStatements.S_mo_292386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hinj hsum
  have key : ∀ g : G, g ≠ 1 → g * g = 1 → ((ρ g : Module.End K V)) = -1 := by
    intro g hg1 hgg
    obtain ⟨c, k, hck⟩ := hsum g 1
    rw [map_one, Units.val_one] at hck
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hck
      exact eq_neg_of_add_eq_zero_left hck
    · exfalso
      apply hg1
      have hA : (ρ g : Module.End K V) * (ρ g : Module.End K V) = 1 := by
        rw [← Units.val_mul, ← map_mul, hgg, map_one, Units.val_one]
      have hinv : (c⁻¹ • (ρ k⁻¹ : Module.End K V)) * (c • (ρ k : Module.End K V)) = 1 := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, ← Units.val_mul, ← map_mul,
          inv_mul_cancel, map_one, Units.val_one]
      have h0 : ((ρ g : Module.End K V) + 1) * ((ρ g : Module.End K V) - 1) = 0 := by
        rw [add_mul, mul_sub, mul_sub, hA]; simp only [one_mul, mul_one]; abel
      have h1 : (ρ g : Module.End K V) - 1 = 0 := by
        calc (ρ g : Module.End K V) - 1
            = ((c⁻¹ • (ρ k⁻¹ : Module.End K V)) * (c • (ρ k : Module.End K V))) *
                ((ρ g : Module.End K V) - 1) := by rw [hinv, one_mul]
          _ = (c⁻¹ • (ρ k⁻¹ : Module.End K V)) * (((ρ g : Module.End K V) + 1) *
                ((ρ g : Module.End K V) - 1)) := by rw [← hck, mul_assoc]
          _ = 0 := by rw [h0, mul_zero]
      apply hinj
      apply Units.ext
      rw [map_one, Units.val_one]
      exact sub_eq_zero.1 h1
  intro g h hg hh hgg hhh
  apply hinj
  apply Units.ext
  rw [key g hg hgg, key h hh hhh]
