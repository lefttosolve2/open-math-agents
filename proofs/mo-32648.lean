import OMAStatements.S_mo_32648
import Mathlib

/-!
The character χ lands in a commutative group of exponent p, so it factors through the
mod-p homology H₁ = Gᵃᵇ / (Gᵃᵇ)^p. Hence ker q ≤ ker χ, so q g lies in q(ker χ) iff g ∈ ker χ.
Since F is injective and preserves q(ker χ), and q ∘ f = F ∘ q, the claim follows.
-/

theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G _ p _ χ _ f F hfF hF g
  have hpow : ∀ x : Multiplicative (ZMod p), x ^ p = 1 := by
    intro x
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hker : ∀ g, OMA.S_mo_32648.q G p g = 1 → χ g = 1 := by
    intro g hg
    have hg' : (QuotientGroup.mk' (OMA.S_mo_32648.Powers G p)) (Abelianization.of g) = 1 := hg
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hg'
    obtain ⟨y, hy⟩ := hg'
    rw [← Abelianization.lift_apply_of χ g, ← hy, powMonoidHom_apply, map_pow, hpow]
  have hiff : ∀ g, OMA.S_mo_32648.q G p g ∈ χ.ker.map (OMA.S_mo_32648.q G p) ↔ g ∈ χ.ker := by
    intro g
    constructor
    · rintro ⟨k, hk, hkg⟩
      have h1 : OMA.S_mo_32648.q G p (k⁻¹ * g) = 1 := by
        rw [map_mul, map_inv, hkg, inv_mul_cancel]
      have h2 := hker _ h1
      have hk' : χ k = 1 := hk
      show χ g = 1
      rw [map_mul, map_inv, hk', inv_one, one_mul] at h2
      exact h2
    · exact Subgroup.mem_map_of_mem _
  calc f g ∈ χ.ker ↔ OMA.S_mo_32648.q G p (f g) ∈ χ.ker.map (OMA.S_mo_32648.q G p) :=
        (hiff _).symm
    _ ↔ F (OMA.S_mo_32648.q G p g) ∈
        (χ.ker.map (OMA.S_mo_32648.q G p)).map F.toMonoidHom := by rw [hfF, hF]
    _ ↔ OMA.S_mo_32648.q G p g ∈ χ.ker.map (OMA.S_mo_32648.q G p) := by
        rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    _ ↔ g ∈ χ.ker := hiff g
