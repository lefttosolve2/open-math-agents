import Mathlib

namespace OMA.S_mo_211159

/-!
MathOverflow 211159: Why can't a nonabelian group be 75% abelian? (The 5/8 Theorem)
https://mathoverflow.net/questions/211159

In any finite nonabelian group `G`, at most 5/8 of all ordered pairs `(x, y) ∈ G × G`
commute: `8 * |{(x, y) ∈ G × G | x * y = y * x}| ≤ 5 * |G|²`.
-/

theorem main :
    ∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G],
      (∃ a b : G, a * b ≠ b * a) →
      8 * (Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card ≤
        5 * (Fintype.card G) ^ 2 := by
  sorry

end OMA.S_mo_211159
