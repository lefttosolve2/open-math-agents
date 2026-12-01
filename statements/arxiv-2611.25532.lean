import Mathlib

/-!
# Two Cayley-table entries certify noncommutativity
Andrey M. Chernev and Nikolay A. Chernev, Proposition 1: a nonabelian group
can be certified as such by two filled Cayley-table cells. The theorem
formalizes their construction: for noncommuting a and b, the four labels
a, b, ab, ba are distinct, and any binary operation agreeing on the two
specified cells is noncommutative. It applies to finite and infinite groups.

Source: https://arxiv.org/abs/2611.25532, Proposition 1
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_25532

theorem main : ∀ (G : Type*) [Group G] (a b : G), a*b ≠ b*a →
    a ≠ b ∧ a*b ≠ a ∧ a*b ≠ b ∧ b*a ≠ a ∧ b*a ≠ b ∧
    ∀ T : G → G → G, T a b = a*b → T b a = b*a → T a b ≠ T b a := by sorry

end OMA.S_arxiv_2611_25532