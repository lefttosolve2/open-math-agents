import OMAStatements.S_mo_328425
import Mathlib

/-!
# Proof for mo-328425: Bijectivity of the induced quotient group map

Given `K = L.comap f` and surjectivity of `(QuotientGroup.mk' L).comp f`,
`QuotientGroup.map K L f h.le` is surjective immediately from surjectivity onto
`H ⧸ L`, and injective because `f (g₁⁻¹ * g₂) ∈ L` implies `g₁⁻¹ * g₂ ∈ K`.
-/

/-- Proof of `OMA.S_mo_328425.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hsurj
  constructor
  · intro q₁ q₂
    refine QuotientGroup.induction_on q₁ (fun g₁ => ?_)
    refine QuotientGroup.induction_on q₂ (fun g₂ hq => ?_)
    change (QuotientGroup.mk (f g₁) : H ⧸ L) = QuotientGroup.mk (f g₂) at hq
    rw [QuotientGroup.eq] at hq ⊢
    rw [← map_inv, ← map_mul] at hq
    rwa [h]
  · intro q
    obtain ⟨g, hg⟩ := hsurj q
    refine ⟨QuotientGroup.mk g, ?_⟩
    simpa [QuotientGroup.map_mk] using hg
