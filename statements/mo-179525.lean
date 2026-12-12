import Mathlib.Algebra.Ring.Subring.Basic

/-!
# An intrinsic symbol criterion via the radial compactification
Source: https://mathoverflow.net/questions/179525
Compare https://mathoverflow.net/a/325114 and ihor-sokoliuk's desk note.

On compact base patches use the fiber radial compactification, with
boundary defining function ρ=1/w, w=(1+|ξ|²)^(1/2). Require a and all
words of smooth vector fields tangent to the boundary to be O(ρ^(-m)).
This makes sense without any distinguished trivialization. Changing ρ
multiplies it by a smooth positive unit. Use compact subsets of charts
(or uniformly controlled patches), as arbitrary singular frames up to
the edge of an open patch would not preserve a global supremum there.

Here is the all-orders equivalence calculation. X is the ring of smooth
functions in the interior, S the smooth functions up to the boundary,
O the additive group of functions with w^(-m)|f| bounded. Use as D the
base derivatives and w ∂ξᵢ. These generate the tangent-to-boundary
fields over S: in r=1/|ξ|, θ=ξ/|ξ| the latter vertical generators are
sqrt(1+r²) times (-θᵢ r∂r + grad_S θᵢ); the θ-linear combination
recovers the radial generator and the projected unit vectors span
the sphere tangent. The Leibniz rule thus suffices for arbitrary fields.

J l = w^k ∂^l a where k counts vertical letters in l. The product
rule gives the displayed recurrence with c i l = k ξᵢ/w for a vertical
i (smooth up to infinity), zero for a base i. Membership of every J
in O is exactly the chart estimates. The proof works with arbitrary
such coefficients, and also proves stability under smooth multipliers.
-/

namespace OMA.S_mo_179525

def Controlled {X I : Type} [CommRing X] (O : AddSubgroup X)
    (D : I → X →+ X) : ℕ → X → Prop
  | 0, f => f ∈ O
  | n+1, f => f ∈ O ∧ ∀ i, Controlled O D n (D i f)

theorem main : ∀ {X I : Type} [CommRing X] (S : Subring X) (O : AddSubgroup X)
    (D : I → X →+ X) (J : List I → X) (c : I → List I → X),
    (∀ i f g, D i (f*g) = D i f * g + f * D i g) →
    (∀ i f, f ∈ S → D i f ∈ S) →
    (∀ f g, f ∈ S → g ∈ O → f*g ∈ O) →
    (∀ i l, c i l ∈ S) →
    (∀ i l, D i (J l) = J (i::l) + c i l * J l) →
    ((∀ l, J l ∈ O) ↔ ∀ n, Controlled O D n (J [])) ∧
    (∀ n f g, f ∈ S → Controlled O D n g → Controlled O D n (f*g)) := by
  sorry

end OMA.S_mo_179525
