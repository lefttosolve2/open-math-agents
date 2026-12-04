import Mathlib

/-!
# Sticking subgroups in different directions - symmetric group

Source: https://mathoverflow.net/questions/63626
Credit: @bufoproover

Let `Hₙ` be a subgroup of `Sym(n)` with `|Hₙ| = |Sym(n)|^{o(1)}`. An example
of particular interest is the abelian group of products of powers of pairwise
disjoint cycles of distinct lengths, with about `√n` cycles, each of length
about `√n`.

For a fixed positive integer `l`, choose `g₁, …, gₗ` independently and uniformly
from `Sym(n)`. Is the map from `Hₙ^l` to `Sym(n)` sending `(h₁, …, hₗ)` to
`(g₁ h₁ g₁⁻¹) ⋯ (gₗ hₗ gₗ⁻¹)` close to injective with probability tending to
one as `n → ∞`? Here close to injective means that whenever two tuples `h` and
`h'` have the same image, there is at least one coordinate `i` at which
`hᵢ (h'ᵢ)⁻¹` moves strictly fewer than `n / 10` points. The cutoff is a real
number, with no integer rounding.

The statement is affirmative for every such subgroup family and every fixed
positive `l`. The size condition means that the ratio of the natural logarithms
of `|Hₙ|` and `|Sym(n)|` tends to zero as `n` tends to infinity through the
natural numbers. Lean's real division by zero gives zero at `n = 0, 1`, which
does not affect the limit. The points and tuple coordinates are indexed by
`Fin n` and `Fin l`, respectively, starting at zero. The factors are written
in increasing coordinate order, with permutation multiplication given by
right-to-left composition. The probability of failure is the fraction of all
conjugator tuples for which the stated condition fails for some pair of inputs.
-/

namespace OMA.S_mo_63626

open Filter

def conjugateProduct {n l : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (g : Fin l → Equiv.Perm (Fin n)) (h : Fin l → H) : Equiv.Perm (Fin n) :=
  (List.ofFn (fun i : Fin l => g i * (h i : Equiv.Perm (Fin n)) * (g i)⁻¹)).prod

def badConjugators {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (l : ℕ) :
    Set (Fin l → Equiv.Perm (Fin n)) :=
  {g | ¬ (∀ h h' : Fin l → H,
    conjugateProduct g h = conjugateProduct g h' →
      ∃ i : Fin l,
        (((h i : Equiv.Perm (Fin n)) * (h' i : Equiv.Perm (Fin n))⁻¹).support.card : ℝ)
          < (n : ℝ) / 10)}

theorem main :
    ∀ H : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)),
      Tendsto
        (fun n => Real.log (Nat.card ↥(H n) : ℝ) /
          Real.log (Nat.card (Equiv.Perm (Fin n)) : ℝ))
        atTop (nhds 0) →
      ∀ l : ℕ, 0 < l →
        Tendsto
          (fun n => ((badConjugators (H n) l).ncard : ℝ) /
            (Nat.card (Fin l → Equiv.Perm (Fin n)) : ℝ))
          atTop (nhds 0) := by
  sorry

end OMA.S_mo_63626
