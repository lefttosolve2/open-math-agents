import Mathlib

/-!
# Canonical and self intersections at a semistable node

Source: https://mathoverflow.net/questions/487260 (manifold)
Credit: @asternberg

For a vertical prime let a,b ∈ {0,1} indicate which geometric branches at
the centre belong to it. Put μ=a+b, and multiply the local corrections by
the residue degree. A self-node has μ=2. At a regular point of the total
surface the two corrections are +μ and −μ² by the ordinary formula.
At a singular node xy=π^e, e≥2, the canonical degree is unchanged and
the correction to the rational self intersection is
−a²−b²+(a−b)²/e. In particular it is −(e−1)/e for one branch and −2
for a self-node, even when this blow-up does not resolve the surface.

The node has conductance 1/e on the rational intersection graph.
Linear interpolation of the pullback solves the degree-zero equations
on the exceptional chain. The first blow-up inserts an end vertex
on each side (the same one if e=2), with zero strict-transform
coefficient. We compute the bilinear change for arbitrary branch
weights. The monomial identities check the side and middle charts.
-/

namespace OMA.S_mo_487260

def interpolate (a b : ℚ) (e i : ℕ) : ℚ := a + i*(b-a)/(e:ℚ)
def edge (e : ℕ) (a b c d : ℚ) : ℚ := -(a-b)*(c-d)/(e:ℚ)
def change (e : ℕ) (a b : ℚ) := -a^2-b^2+(a-b)^2/(e:ℚ)

/-- Vertices store normalization genus and divisor weight. Each edge
stores thickness and the weights at the two ends, repeated for a loop. -/
def dual (V : List (ℚ × ℚ)) (L : List (ℕ × ℚ × ℚ)) :=
  (V.map fun v => (2*v.1-2)*v.2).sum + (L.map fun l => l.2.1+l.2.2).sum

def selfInt (L : List (ℕ × ℚ × ℚ)) :=
  (L.map fun l => edge l.1 l.2.1 l.2.2 l.2.1 l.2.2).sum

def subdivide (e : ℕ) (a b : ℚ) : List (ℕ × ℚ × ℚ) :=
  if e = 2 then [(1,a,0),(1,0,b)] else [(1,a,0),(e-2,0,0),(1,0,b)]

theorem main :
    (∀ (R : Type) [CommRing R] (n : ℕ) (x y t u : R),
      (y^(n+1)*t^(n+2))*y = (y*t)^(n+2) ∧
      y*(y*x)-(y*t)^(n+2) = y^2*(x-y^n*t^(n+2)) ∧
      (u*x)*(u*y)-u^(n+2) = u^2*(x*y-u^n)) ∧
    ∀ (e : ℕ), 2 ≤ e →
      (∀ (a b : ℚ), interpolate a b e 0 = a ∧ interpolate a b e e = b ∧
        (∀ i, interpolate a b e i + interpolate a b e (i+2) =
          2*interpolate a b e (i+1)) ∧
        (∀ f : ℕ → ℚ, f 0 = a → f e = b →
          (∀ i, i+2 ≤ e → f i + f (i+2) = 2*f (i+1)) →
          ∀ i ≤ e, f i = interpolate a b e i)) ∧
      (∀ a b c d : ℚ,
        (∑ i ∈ Finset.range e,
          edge 1 (interpolate a b e i) (interpolate a b e (i+1))
            (interpolate c d e i) (interpolate c d e (i+1))) = edge e a b c d ∧
        edge 1 a 0 c 0 + edge 1 0 b 0 d - edge e a b c d =
          -c*interpolate a b e 1 - d*interpolate a b e (e-1)) ∧
      (∀ (V : List (ℚ × ℚ)) (L : List (ℕ × ℚ × ℚ)) (a b : ℚ),
        let old := (e,a,b)::L
        let newL := subdivide e a b ++ L
        let newV := List.replicate (if e=2 then 1 else 2) ((0,0) : ℚ × ℚ) ++ V
        dual newV newL = dual V old ∧
          selfInt newL = selfInt old + change e a b) ∧
      change e 1 0 = -((e:ℚ)-1)/e ∧ change e 0 1 = -((e:ℚ)-1)/e ∧
        change e 1 1 = -2 := by
  sorry

end OMA.S_mo_487260
