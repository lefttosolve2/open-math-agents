import Mathlib

/-! # Bezout theorem and real solutions
https://mathoverflow.net/questions/416273

A family in the displayed form (expand the square to get leading term
`w^4*v^4`). Subtract the first equation from the second: the resulting
system has degrees eight and one away from `t = 0`. Eight bounds every
finite complex fiber, but the fiber at `(1,0)` has twelve real points.
-/
namespace OMA.S_mo_416273

def p {K : Type*} [CommRing K] (s w v : K) : K :=
  ((w-1)*(w+1)*(v-1)*(v+1))^2 + s*((w+v-4)*(w+v-5)*(w+v-6))^2

def zeros {K : Type*} [CommRing K] (s t : K) : Set (K × K) :=
  {x | p s x.1 x.2 = 0 ∧ p s x.1 x.2 + t*(x.1+x.2) = 0}

theorem main :
    (∀ (s t : ℂ), (zeros s t).Finite → ∃ S : Finset (ℂ × ℂ),
      (S : Set (ℂ × ℂ)) = zeros s t ∧ S.card ≤ 8) ∧
    (∀ (s t : ℂ), t ≠ 0 → (zeros s t).Finite) ∧
    (∃ S : Finset (ℝ × ℝ), (S : Set (ℝ × ℝ)) = zeros 1 0 ∧ S.card = 12) ∧
    (∀ y : ℝ, (1,y) ∈ zeros (0 : ℝ) 0) := by sorry

end OMA.S_mo_416273
