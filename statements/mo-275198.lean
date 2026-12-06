import Mathlib

/-!
# Products of two conjugates in `Diff₀^c(ℝⁿ)`

Source: MathOverflow question 275198, https://mathoverflow.net/questions/275198
(asked by Jarek Kędra).

Let `G = Diff₀^c(ℝⁿ)`, `n ≥ 1`, be the group of compactly supported diffeomorphisms of `ℝⁿ` that
are isotopic to the identity through compactly supported isotopies. By work of
Burago–Ivanov–Polterovich and Tsuboi, for any two nontrivial `f, g ∈ G`, `f` is a product of at
most six conjugates (in `G`) of `g^{±1}`. The question asks: "Is there an example of two
nontrivial diffeomorphisms `f, g ∈ G` such that `f` cannot be expressed as a product of up to two
conjugates (in `G`) of `g^{±1}`?" `main` states the affirmative answer.

Formalization. Elements of `G` are permutations `f` of `ℝⁿ` (modelled as
`EuclideanSpace ℝ (Fin n)`) for which there is a family `F t` of permutations with `F 0 = id`,
`F 1 = f`, such that `(t, x) ↦ F t x` and `(t, x) ↦ (F t)⁻¹ x` are smooth on `ℝ × ℝⁿ`, and all
`F t` are the identity outside one fixed compact set. Any isotopy on `[0, 1]` can be
reparametrized to be constant near the endpoints and then extended to all `t ∈ ℝ`, so this is
the usual group. Conjugates are taken by elements of `G`, and "a product of up to two conjugates"
means a product of one or of two such conjugates (the empty product is excluded by `f ≠ 1`).
The question fixes an arbitrary `n ≥ 1`, and an example in any one dimension answers it, so
`main` asserts that such an example exists for some `n ≥ 1`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_275198

open scoped ContDiff

def IsCompactlySupportedIsotopy {n : ℕ} (F : ℝ → Equiv.Perm (EuclideanSpace ℝ (Fin n))) :
    Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (F p.1).symm p.2) ∧
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ ∀ t x, x ∉ K → F t x = x

def InDiffZeroC {n : ℕ} (f : Equiv.Perm (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ F : ℝ → Equiv.Perm (EuclideanSpace ℝ (Fin n)),
    IsCompactlySupportedIsotopy F ∧ F 0 = 1 ∧ F 1 = f

theorem main : ∃ n : ℕ, 1 ≤ n ∧ ∃ f g : Equiv.Perm (EuclideanSpace ℝ (Fin n)),
    InDiffZeroC f ∧ InDiffZeroC g ∧ f ≠ 1 ∧ g ≠ 1 ∧
    (∀ a : Equiv.Perm (EuclideanSpace ℝ (Fin n)), InDiffZeroC a →
      ∀ k : ℤ, (k = 1 ∨ k = -1) → f ≠ a * g ^ k * a⁻¹) ∧
    ∀ a b : Equiv.Perm (EuclideanSpace ℝ (Fin n)), InDiffZeroC a → InDiffZeroC b →
      ∀ k l : ℤ, (k = 1 ∨ k = -1) → (l = 1 ∨ l = -1) →
        f ≠ a * g ^ k * a⁻¹ * (b * g ^ l * b⁻¹) := by
  sorry

end OMA.S_mo_275198
