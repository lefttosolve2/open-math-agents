import OMAStatements.S_mo_292386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by

  intro K V G _ _ _ _ ρ hρ hadd g h hg hh hgg hhh
  have key : ∀ x : G, x ≠ 1 → x * x = 1 → (↑(ρ x) : Module.End K V) = -1 := by
    intro x hx hxx
    obtain ⟨c, k, hck⟩ := hadd x 1
    rw [map_one, Units.val_one] at hck
    have hsq : (↑(ρ x) : Module.End K V) * ↑(ρ x) = 1 := by
      rw [← Units.val_mul, ← map_mul, hxx, map_one, Units.val_one]
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hck
      exact eq_neg_of_add_eq_zero_left hck
    · exfalso
      apply hx
      apply hρ
      rw [map_one]
      apply Units.ext
      rw [Units.val_one]
      have hinv : (c⁻¹ • (↑(ρ k)⁻¹ : Module.End K V)) * ((↑(ρ x) : Module.End K V) + 1) = 1 := by
        rw [hck, smul_mul_smul_comm, inv_mul_cancel₀ hc, Units.inv_mul, one_smul]
      have hz : ((↑(ρ x) : Module.End K V) + 1) * (↑(ρ x) - 1) = 0 := by
        have e : ((↑(ρ x) : Module.End K V) + 1) * (↑(ρ x) - 1) = ↑(ρ x) * ↑(ρ x) - 1 := by
          noncomm_ring
        rw [e, hsq, sub_self]
      have h0 : (↑(ρ x) : Module.End K V) - 1 = 0 := by
        calc (↑(ρ x) : Module.End K V) - 1
            = ((c⁻¹ • (↑(ρ k)⁻¹ : Module.End K V)) * ((↑(ρ x) : Module.End K V) + 1))
                * (↑(ρ x) - 1) := by rw [hinv, one_mul]
          _ = 0 := by rw [mul_assoc, hz, mul_zero]
      exact sub_eq_zero.1 h0
  have h1 := key g hg hgg
  have h2 := key h hh hhh
  exact hρ (Units.ext (h1.trans h2.symm))
