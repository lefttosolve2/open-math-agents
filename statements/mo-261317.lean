import Mathlib

/-!
# A critical point map for the self-distributive braid group

Source: https://mathoverflow.net/questions/261317

**Question.** Let `B_∞` be the braid group on infinitely many strands, with generators
`σ₁, σ₂, …`, let `sh : B_∞ → B_∞` be the shift homomorphism `σᵢ ↦ σᵢ₊₁`, and give `B_∞` the
self-distributive operation `x * y = x · sh(y) · σ₁ · sh(x⁻¹)`. Does there exist a linear ordering
`L` and a function `Γ : B_∞ → L` such that, for all `x, y ∈ B_∞`,
* `Γ(x * y) ≤ Γ(y)` whenever `Γ(y) < Γ(x)`, and
* `Γ(x * y) > Γ(y)` whenever `Γ(y) ≥ Γ(x)`?

For an algebra of rank-into-rank elementary embeddings the critical point is such a map, so a
negative answer would show that `B_∞` does not embed into such an algebra. `main` states that such
a map exists; a disproof shows that no linear order and map with these two properties exist. The
post records no answer.

Formalization.
* Generators are indexed from `0`, so `σ i` here is `σᵢ₊₁` of the post, and `σ 0` is `σ₁`.
  `BraidInf` is the presented group on generators `σ i` (`i : ℕ`) with the relations
  `σ i σ (i+1) σ i = σ (i+1) σ i σ (i+1)` and `σ i σ j = σ j σ i` for `i + 2 ≤ j`.
* `sh` is induced by `i ↦ i + 1` on generators, which maps relations to relations; it is a
  homomorphism, so `sh(x⁻¹) = sh(x)⁻¹` and `ldOp` is the operation `*` of the post.
* The linear order `L` is taken in `Type`; this loses nothing, since `B_∞` is countable and the
  image of `Γ` is a countable linear order, which embeds into `ℚ`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_261317

/-- The braid relations on the generators `σ i`, `i : ℕ`. -/
def braidRels : Set (FreeGroup ℕ) :=
  Set.range (fun i : ℕ => FreeGroup.of i * FreeGroup.of (i + 1) * FreeGroup.of i *
      (FreeGroup.of (i + 1) * FreeGroup.of i * FreeGroup.of (i + 1))⁻¹) ∪
    {r | ∃ i j : ℕ, i + 2 ≤ j ∧ r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹}

/-- The braid group `B_∞` on infinitely many strands. -/
abbrev BraidInf : Type := PresentedGroup braidRels

/-- The generator `σ i` (the post's `σᵢ₊₁`). -/
def σ (i : ℕ) : BraidInf := PresentedGroup.of i

/-- The shift endomorphism `σ i ↦ σ (i + 1)`. -/
def sh : BraidInf →* BraidInf :=
  PresentedGroup.map (FreeGroup.map (fun i : ℕ => i + 1)) (by
    rintro r (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact Or.inl ⟨i + 1, by simp⟩
    · exact Or.inr ⟨i + 1, j + 1, by omega, by simp⟩)

/-- The self-distributive operation `x * y = x · sh(y) · σ₁ · sh(x⁻¹)`. -/
def ldOp (x y : BraidInf) : BraidInf := x * sh y * σ 0 * sh x⁻¹

/-- Some linear order carries a critical-point-like map on `(B_∞, *)`. -/
theorem main :
    ∃ (L : Type) (_ : LinearOrder L) (Γ : BraidInf → L),
      ∀ x y : BraidInf,
        (Γ y < Γ x → Γ (ldOp x y) ≤ Γ y) ∧ (Γ x ≤ Γ y → Γ y < Γ (ldOp x y)) := by
  sorry

end OMA.S_mo_261317
