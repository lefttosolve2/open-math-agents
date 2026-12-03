import OMAStatements.S_mo_292386

namespace OMA.P_mo_292386
open OMA.S_mo_292386

theorem solution :
    ∀ {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
      (ρ : G →* (Module.End K V)ˣ), Function.Injective ρ →
      (∀ g h, ∃ (c : K) (k : G), (↑(ρ g) : Module.End K V) + ↑(ρ h) = c • ↑(ρ k)) →
      ∀ g h : G, g ≠ 1 → h ≠ 1 → g * g = 1 → h * h = 1 → g = h := by
  intro K V G _ _ _ _ ρ hρ hadd
  have hinv : ∀ g : G, g ≠ 1 → g * g = 1 → (↑(ρ g) : Module.End K V) = -1 := by
    intro g hg1 hg2
    obtain ⟨c, k, hck⟩ := hadd g 1
    simp only [map_one, Units.val_one] at hck
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hck
      exact eq_neg_of_add_eq_zero_left hck
    · exfalso
      have hsq : ((↑(ρ g) : Module.End K V) - 1) * ((↑(ρ g) : Module.End K V) + 1) = 0 := by
        rw [sub_mul, mul_add, mul_one, one_mul]
        have hgg : (↑(ρ g) : Module.End K V) * ↑(ρ g) = 1 := by
          rw [← Units.val_mul, ← map_mul, hg2, map_one, Units.val_one]
        rw [hgg]
        abel
      rw [hck] at hsq
      have hzero : (↑(ρ g) : Module.End K V) - 1 = 0 := by
        have h1 := congrArg (fun T : Module.End K V => (c⁻¹ • T) * ↑((ρ k)⁻¹)) hsq
        simp only [smul_zero, zero_mul, Algebra.mul_smul_comm, smul_smul,
          inv_mul_cancel₀ hc, one_smul, mul_assoc, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, mul_one] at h1
        exact h1
      have hge1 : ρ g = 1 := Units.ext (sub_eq_zero.mp hzero)
      exact hg1 (hρ (hge1.trans (map_one ρ).symm))
  intro g h hg1 hh1 hg2 hh2
  have heq : ρ g = ρ h := Units.ext ((hinv g hg1 hg2).trans (hinv h hh1 hh2).symm)
  exact hρ heq

end OMA.P_mo_292386

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := OMA.P_mo_292386.solution
