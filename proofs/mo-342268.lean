import OMAStatements.S_mo_342268

namespace OMA.S_mo_342268_Proof

theorem key_eq (N : ℕ) [NeZero N] {ζ₀ : AlgebraicClosure ℚ} (h₀ : IsPrimitiveRoot ζ₀ N)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ N) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (a : (ZMod N)ˣ)
    (ha : σ ζ = ζ ^ (a : ZMod N).val) : a = h₀.autToPow ℚ σ := by
  obtain ⟨i, -, hi⟩ := h₀.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have h1 : σ ζ = ζ ^ ((h₀.autToPow ℚ σ : (ZMod N)ˣ) : ZMod N).val := by
    rw [← hi, map_pow, ← h₀.autToPow_spec ℚ σ, ← pow_mul, ← pow_mul, mul_comm]
  rw [ha] at h1
  have := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h1
  exact Units.ext (ZMod.val_injective _ this)

theorem key (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* (AlgebraicClosure ℚ)ˣ) :
    ∃! ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (AlgebraicClosure ℚ)ˣ,
      ∀ (ζ : AlgebraicClosure ℚ), IsPrimitiveRoot ζ N →
        ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (a : (ZMod N)ˣ),
          σ ζ = ζ ^ (a : ZMod N).val → ρ σ = χ a := by
  obtain ⟨ζ₀, h₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) N
  refine ⟨χ.comp (h₀.autToPow ℚ), ?_, ?_⟩
  · intro ζ hζ σ a ha
    rw [key_eq N h₀ hζ σ a ha]
    rfl
  · intro ρ hρ
    ext1 σ
    rw [hρ ζ₀ h₀ σ (h₀.autToPow ℚ σ) (h₀.autToPow_spec ℚ σ).symm]
    rfl

end OMA.S_mo_342268_Proof

theorem OMA.solution : type_of% @OMA.S_mo_342268.main :=
  fun N _ χ => OMA.S_mo_342268_Proof.key N χ
