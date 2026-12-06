import OMAStatements.S_mo_248770

/-!
# Proof of MathOverflow 248770

We verify convexity of the ray `{p : ℝ × ℝ | c ≤ p.1 ∧ p.2 = 4 * p.1}` and the algebraic ratio
`(2π / l)^2 = 4 * (π / l)^2` for `0 < l`.
-/

namespace OMA.S_mo_248770_proof

open OMA.S_mo_248770

private lemma main_proof : type_of% @OMA.S_mo_248770.main := by
  constructor
  · intro c p₁ ⟨hc₁, he₁⟩ p₂ ⟨hc₂, he₂⟩ t₁ t₂ ht₁ ht₂ hsum
    change c ≤ t₁ * p₁.1 + t₂ * p₂.1 ∧ t₁ * p₁.2 + t₂ * p₂.2 = 4 * (t₁ * p₁.1 + t₂ * p₂.1)
    constructor
    · calc c = (t₁ + t₂) * c := by rw [hsum, one_mul]
        _ = t₁ * c + t₂ * c := by ring
        _ ≤ t₁ * p₁.1 + t₂ * p₂.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hc₁ ht₁) (mul_le_mul_of_nonneg_left hc₂ ht₂)
    · rw [he₁, he₂]
      ring
  · intro l hl
    refine ⟨sq_pos_of_pos (div_pos Real.pi_pos hl), ?_⟩
    ring

end OMA.S_mo_248770_proof

open OMA.S_mo_248770_proof in
theorem OMA.solution : type_of% @OMA.S_mo_248770.main := main_proof
