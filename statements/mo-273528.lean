import Mathlib

/-!
# Linear combination of characters

Source: https://mathoverflow.net/questions/273528
Credit: @thechendev-tech

For each `i : ℕ`, let `G i` be a finite abelian group with `|G i| → ∞` as `i → ∞`, and let
`CharGroup (G i)` be its `AlgebraicClosure ℚ`-valued character group. Suppose `S i` is a finite
subset of `CharGroup (G i)` satisfying:
1. For every `ε > 0`, `|⟨S i⟩| ≫ |G i|^(1 - ε)` as `i → ∞` (i.e. there exist `c > 0` and `N`
   such that `c * |G i|^(1 - ε) ≤ |⟨S i⟩|` for all `i ≥ N`).
2. `S i` is `Gal(ℚ̄/ℚ)`-stable: for every `s ∈ S i` and `σ : ℚ̄ ≃ₐ[ℚ] ℚ̄`, the conjugate
   character `s^σ := σ ∘ s` lies in `S i`.
3. There exist a finite set `T ⊂ ℚ̄` independent of `i` and nonzero scalars `a_{i, s} ∈ ℚ̄`
   such that the image of `g ↦ ∑ s ∈ S i, a_{i, s} * s g` is contained in `T`.

The MathOverflow post asks whether one can hope for a power lower bound `|S i| ≫ |G i|^δ`
for some `δ > 0`. We state this conjectured affirmative bound in `main` (allowing `δ`, the
implied constant `c`, and threshold `N` to depend on the sequence); a refutation is a proof
of `¬ main`.
-/

namespace OMA.S_mo_273528

open Filter

/-- An algebraic closure of `ℚ`. -/
abbrev QBar : Type := AlgebraicClosure ℚ

/-- The `QBar`-valued character group of a commutative group `G`. -/
abbrev CharGroup (G : Type*) [CommGroup G] : Type _ := G →* QBarˣ

/-- Galois conjugation of a `QBar`-valued character by `σ ∈ Gal(ℚ̄/ℚ)`. -/
noncomputable def galoisConj {G : Type*} [CommGroup G]
    (σ : QBar ≃ₐ[ℚ] QBar) (χ : CharGroup G) : CharGroup G :=
  (Units.map σ.toRingHom.toMonoidHom).comp χ

/-- Conjectured power lower bound from MathOverflow 273528: for every sequence of finite
abelian groups `G i` with `|G i| → ∞` and character subsets `S i ⊆ CharGroup (G i)`
satisfying (i), (ii), and (iii), there exists `δ > 0` such that `|S i| ≫ |G i|^δ`. -/
theorem main :
    ∀ (G : ℕ → Type) (_ : ∀ i, CommGroup (G i)) (_ : ∀ i, Fintype (G i))
      (S : ∀ i, Finset (CharGroup (G i))),
      Tendsto (fun i => Fintype.card (G i)) atTop atTop →
      (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
        c * (Fintype.card (G i) : ℝ) ^ (1 - ε) ≤
          (Nat.card ↥(Subgroup.closure (S i : Set (CharGroup (G i)))) : ℝ)) →
      (∀ i : ℕ, ∀ s ∈ S i, ∀ σ : QBar ≃ₐ[ℚ] QBar, galoisConj σ s ∈ S i) →
      (∃ T : Finset QBar, ∀ i : ℕ, ∃ a : CharGroup (G i) → QBar,
        (∀ s ∈ S i, a s ≠ 0) ∧
        ∀ g : G i, (∑ s ∈ S i, a s * ((s g : QBarˣ) : QBar)) ∈ T) →
      ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
        c * (Fintype.card (G i) : ℝ) ^ δ ≤ ((S i).card : ℝ) := by
  sorry

end OMA.S_mo_273528
