import Mathlib

/-!
# Stable commutator length of elements in free groups.

Source: https://mathoverflow.net/questions/126195
Credit: @SirMacke

The question asks how the bound `scl(g) ≥ 1/2` (Duncan–Howie) for nontrivial elements `g` of the
commutator subgroup of a free group follows from Comerford–Edmunds. We state the mathematical result
under discussion, with the definitions of the question:

* `cl g` is the smallest `k` such that `g` is a product of `k` commutators
  (`sInf ∅ = 0` is never used on `[F, F]`, where this set is nonempty);
* `scl g := lim_{n → ∞} cl (g ^ n) / n`.

Statement: for every free group `F` (on any set of generators) and every `g ≠ 1` in `[F, F]`,
the limit defining `scl g` exists and is at least `1/2`.
-/

namespace OMA.S_mo_126195

open Filter Topology

/-- Commutator length: the least number of commutators `a * b * a⁻¹ * b⁻¹` whose product is `g`. -/
noncomputable def cl {G : Type*} [Group G] (g : G) : ℕ :=
  sInf {k : ℕ | ∃ a b : Fin k → G, (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = g}

theorem main :
    ∀ (α : Type) (g : FreeGroup α), g ∈ commutator (FreeGroup α) → g ≠ 1 →
      ∃ L : ℝ, Tendsto (fun n : ℕ => (cl (g ^ n) : ℝ) / n) atTop (𝓝 L) ∧ (1 / 2 : ℝ) ≤ L := by
  sorry

end OMA.S_mo_126195
