import FormalConjectures.OEIS.«261876»

/-!
# OeisA261876.conjecture_3: split off the finite range

H1 is part (ii) for n ≤ 100 (explicit representations for each of the seven triples), H2 the
open part n > 100.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA261876_conjecture_3_R1

/-- The finite range n ≤ 100. -/
def H1 : Prop :=
  ∀ t : ℕ × ℕ × ℕ, t ∈ OeisA261876.triples → ∀ n : ℕ, n ≤ 100 →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x * y * (t.1 * x ^ 2 + t.2.1 * y ^ 2 + t.2.2 * z ^ 2))

/-- The open part: n > 100. -/
def H2 : Prop :=
  ∀ t : ℕ × ℕ × ℕ, t ∈ OeisA261876.triples → ∀ n : ℕ, 100 < n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x * y * (t.1 * x ^ 2 + t.2.1 * y ^ 2 + t.2.2 * z ^ 2))

theorem main : H1 → H2 → type_of% @OeisA261876.conjecture_3 := by
  intro h1 h2 t ht n
  rcases Nat.lt_or_ge 100 n with hN | hN
  · exact h2 t ht n hN
  · exact h1 t ht n hN

end OMA.R_OeisA261876_conjecture_3_R1
