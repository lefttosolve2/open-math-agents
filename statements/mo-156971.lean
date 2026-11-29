import Mathlib

/-!
# Increasing towers of subsets versus linear independence over GF(2)

Source: https://mathoverflow.net/questions/156971
Credit: @marcusbuffett

Question (MathOverflow 156971, 2014). Fix `k` and let `X` be a set of subsets of
`{1, …, k}`. Call `X` a *tower* if its elements can be listed as `x₁, …, xₙ` so that the
unions `Yⱼ = x₁ ∪ ⋯ ∪ xⱼ` form a strictly increasing chain
`∅ ⊊ Y₁ ⊊ Y₂ ⊊ ⋯ ⊊ Yₙ`. The asker observes from examples that `X` seems to be a tower
exactly when the indicator vectors of its elements are linearly independent over `GF(2)`,
and asks for such a simpler criterion.

`main` states that this criterion is not correct: it is not true that for every `k` and every
finite family `X` of subsets of `Fin k`, `X` is a tower if and only if the indicator vectors
of its members are linearly independent over `ZMod 2`.

Conventions:
* The ground set `{1, …, k}` is `Fin k`; `X` is a `Finset (Finset (Fin k))`.
* An ordering of `X` is a duplicate-free list `l` whose members are exactly the members of
  `X`; `Y j` is the union of the first `j + 1` entries of `l`.
* The indicator vector of `s` is `fun i => if i ∈ s then 1 else 0 : Fin k → ZMod 2`, and the
  family is indexed by the members of `X`.
-/

namespace OMA.S_mo_156971

/-- The union of the first `j + 1` entries of the list `l`. -/
def prefixUnion {k : ℕ} (l : List (Finset (Fin k))) (j : ℕ) : Finset (Fin k) :=
  ((l.take (j + 1)).foldr (· ∪ ·) ∅)

/-- `X` is a tower: some ordering of its elements has strictly increasing prefix unions
`∅ ⊊ Y₁ ⊊ ⋯ ⊊ Yₙ`. -/
def IsTower {k : ℕ} (X : Finset (Finset (Fin k))) : Prop :=
  ∃ l : List (Finset (Fin k)), l.Nodup ∧ (∀ s, s ∈ l ↔ s ∈ X) ∧
    (l ≠ [] → ∅ ⊂ prefixUnion l 0) ∧
    ∀ j, j + 1 < l.length → prefixUnion l j ⊂ prefixUnion l (j + 1)

/-- The indicator vector of a subset of `Fin k` over `GF(2)`. -/
def indicator {k : ℕ} (s : Finset (Fin k)) : Fin k → ZMod 2 :=
  fun i => if i ∈ s then 1 else 0

/-- The asker's conjectured criterion (tower ⇔ linear independence over `GF(2)`) fails. -/
theorem main :
    ¬ ∀ (k : ℕ) (X : Finset (Finset (Fin k))),
      IsTower X ↔ LinearIndependent (ZMod 2) (fun s : X => indicator (s : Finset (Fin k))) := by
  sorry

end OMA.S_mo_156971
