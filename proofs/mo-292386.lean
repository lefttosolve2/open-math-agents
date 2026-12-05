import OMAStatements.S_mo_292386
open OMA.S_mo_292386
namespace OMAAux_S_mo_292386

theorem main_aux :
    ∀ {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
      (ρ : G →* (Module.End K V)ˣ), Function.Injective ρ →
      (∀ g h, ∃ (c : K) (k : G), (↑(ρ g) : Module.End K V) + ↑(ρ h) = c • ↑(ρ k)) →
      ∀ g h : G, g ≠ 1 → h ≠ 1 → g * g = 1 → h * h = 1 → g = h  := by
  intro K V G _ _ _ _ ρ hρ hsum g h hg hh hg2 hh2
  have key : ∀ g : G, g ≠ 1 → g * g = 1 → (↑(ρ g) : Module.End K V) = -1 := by
    intro g hg hg2
    obtain ⟨c, k, hck⟩ := hsum 1 g
    rw [map_one, Units.val_one] at hck
    obtain ⟨A, hA⟩ : ∃ A : Module.End K V, A = ↑(ρ g) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : Module.End K V, B = ↑(ρ k) := ⟨_, rfl⟩
    rw [← hA, ← hB] at hck
    rw [← hA]
    have hA2 : A * A = 1 := by rw [hA, ← Units.val_mul, ← map_mul, hg2, map_one, Units.val_one]
    have hsq : (1 + A) * (1 + A) = (1 + A) + (1 + A) := by
      rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, hA2, add_comm A 1]
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hck
      exact eq_neg_of_add_eq_zero_right hck
    exfalso
    rw [hck, smul_mul_smul_comm, ← smul_add, mul_smul] at hsq
    have h1 : c • (B * B) = B + B := by
      have := congrArg (fun T : Module.End K V => c⁻¹ • T) hsq
      simpa [inv_smul_smul₀ hc] using this
    have hBu : IsUnit B := hB ▸ (ρ k).isUnit
    have h2 : c • B = 1 + 1 := by
      apply hBu.mul_right_cancel
      rw [smul_mul_assoc, h1, add_mul, one_mul]
    rw [h2] at hck
    have h3 : A = 1 := add_left_cancel hck
    apply hg
    apply hρ
    rw [map_one]
    exact Units.ext (by rw [← hA, h3, Units.val_one])
  apply hρ
  exact Units.ext (by rw [key g hg hg2, key h hh hh2])
end OMAAux_S_mo_292386

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by exact @OMAAux_S_mo_292386.main_aux
