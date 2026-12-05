import OMAStatements.S_mo_292386

/-!
# Proof for MathOverflow 292386

If `ρ : G →* (Module.End K V)ˣ` is injective and `ρ g + ρ h ∈ K • ρ(G)` for all `g, h : G`,
then any involution `g : G` (`g * g = 1`, `g ≠ 1`) satisfies `↑(ρ g) + 1 = c • ↑(ρ k)`. If `c ≠ 0`,
`↑(ρ g) + 1` is a unit while `(↑(ρ g) + 1) * (↑(ρ g) - 1) = ↑(ρ (g * g)) - 1 = 0`, forcing
`↑(ρ g) = 1` and `g = 1`. Thus `c = 0` and every nonidentity involution maps to `-1`, so at most
one nonidentity involution can exist in `G`.
-/

/-- Proof of `OMA.S_mo_292386.main`: an almost additively closed linear group contains at most
one nonidentity involution (mapped to `-1`). -/
theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hinj hadd g h hg1 hh1 hgg hhh
  have heq_neg : ∀ x : G, x ≠ 1 → x * x = 1 → (↑(ρ x) : Module.End K V) = -1 := by
    intro x hx1 hxx
    obtain ⟨c, k, hck⟩ := hadd x 1
    have h1 : (↑(ρ x) : Module.End K V) + 1 = c • (↑(ρ k) : Module.End K V) := by
      simpa using hck
    by_cases hc : c = 0
    · rw [hc, zero_smul] at h1
      exact eq_neg_of_add_eq_zero_left h1
    · have hmul : ((↑(ρ x) : Module.End K V) + 1) * ((↑(ρ x) : Module.End K V) - 1) = 0 := by
        have hsq : (↑(ρ x) : Module.End K V) * ↑(ρ x) = 1 := by
          rw [← Units.val_mul, ← ρ.map_mul, hxx, ρ.map_one, Units.val_one]
        calc
          ((↑(ρ x) : Module.End K V) + 1) * ((↑(ρ x) : Module.End K V) - 1)
              = ↑(ρ x) * ↑(ρ x) - 1 := by noncomm_ring
          _ = 0 := by rw [hsq, sub_self]
      rw [h1] at hmul
      have hinv : (c⁻¹ • (↑(ρ k⁻¹) : Module.End K V)) * (c • (↑(ρ k) : Module.End K V)) = 1 := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul,
          ← Units.val_mul, ← ρ.map_mul, inv_mul_cancel, ρ.map_one, Units.val_one]
      have hx_sub : (↑(ρ x) : Module.End K V) - 1 = 0 := by
        calc
          (↑(ρ x) : Module.End K V) - 1
              = 1 * ((↑(ρ x) : Module.End K V) - 1) := (one_mul _).symm
          _ = ((c⁻¹ • (↑(ρ k⁻¹) : Module.End K V)) * (c • (↑(ρ k) : Module.End K V))) *
                ((↑(ρ x) : Module.End K V) - 1) := by rw [hinv]
          _ = (c⁻¹ • (↑(ρ k⁻¹) : Module.End K V)) *
                ((c • (↑(ρ k) : Module.End K V)) * ((↑(ρ x) : Module.End K V) - 1)) := mul_assoc _ _ _
          _ = 0 := by rw [hmul, mul_zero]
      have hxeq1 : ρ x = 1 := Units.ext (sub_eq_zero.mp hx_sub)
      exact absurd (hinj (hxeq1.trans ρ.map_one.symm)) hx1
  have hpg : ρ g = ρ h := Units.ext ((heq_neg g hg1 hgg).trans (heq_neg h hh1 hhh).symm)
  exact hinj hpg
