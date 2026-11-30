import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture

-- Reduction ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1 of step ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i
-- Credit: @Oceanswave

/-!
# Lucas Prime-Divisor Criterion and Explicit Finset-Ratio Reduction for Artin's Conjecture (Part I)

Applies three structural normalizations to Part I of Artin's primitive root conjecture:
1. Replaces `¬ IsSquare a` and `a ≠ -1` by `2 ≤ a.natAbs` and `∀ m : ℤ, m ^ 2 ≠ a`.
2. Removes the exceptional prime `p = 2` (changing the prime count by at most `1`, which vanishes
   modulo `π(b) → ∞`) and replaces `orderOf (a : ZMod p) = p - 1` by the prime-divisor Lucas
   criterion `¬ (p : ℤ) ∣ a ∧ ∀ q, q.Prime → q ∣ (p - 1) → (a : ZMod p) ^ ((p - 1) / q) ≠ 1`.
3. Eliminates `Set.HasDensity`, `Set.partialDensity`, `Set.ncard`, and `orderOf` in favor of an
   explicit `Finset.card` ratio limit over `Finset.range b`.
-/

open ArtinPrimitiveRootsConjecture
open scoped Classical

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1

def H1 : Prop :=
  (∀ a : ℤ, 2 ≤ a.natAbs → (∀ m : ℤ, m ^ 2 ≠ a) →
    ∃ x : ℝ, 0 < x ∧
      Filter.Tendsto (fun b : ℕ =>
        (((Finset.range b).filter (fun p : ℕ =>
          p.Prime ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ a) ∧
          ∀ q : ℕ, q.Prime → q ∣ (p - 1) → (a : ZMod p) ^ ((p - 1) / q) ≠ 1)).card : ℝ) /
        (((Finset.range b).filter Nat.Prime).card : ℝ))
        Filter.atTop (nhds x)) →
  (∀ (a : ℤ), ¬ IsSquare a → a ≠ -1 →
    ∃ x > 0, (S a).HasDensity x {p | p.Prime})

def H2 : Prop :=
  ∀ a : ℤ, 2 ≤ a.natAbs → (∀ m : ℤ, m ^ 2 ≠ a) →
    ∃ x : ℝ, 0 < x ∧
      Filter.Tendsto (fun b : ℕ =>
        (((Finset.range b).filter (fun p : ℕ =>
          p.Prime ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ a) ∧
          ∀ q : ℕ, q.Prime → q ∣ (p - 1) → (a : ZMod p) ^ ((p - 1) / q) ≠ 1)).card : ℝ) /
        (((Finset.range b).filter Nat.Prime).card : ℝ))
        Filter.atTop (nhds x)

theorem main : H1 → H2 → type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1
