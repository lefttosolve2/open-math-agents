import Mathlib

/-!
# Product formulas for two rank-two Lusztig q-multiplicities

MathOverflow 339470 asks for product formulas outside the type A tableau case.
https://mathoverflow.net/questions/339470

For the zero weight in the adjoint representations of types B₂ and G₂ the
products are q(1 + q²) and q(1 + q⁴), respectively. The definitions below use
the alternating Weyl sum of q-weighted Kostant partitions in simple-root
coordinates. Weyl orbit coordinates are doubled to include the Weyl vector
of B₂. The sums enumerate the dihedral Weyl group by rotations and reflections.
-/

namespace OMA.S_mo_339470

-- Count the roots in each partition, with multiplicity. After choosing the
-- non-simple-root counts, the two simple-root counts are forced.
def partitionDegrees : List (ℕ × ℕ) → ℕ → ℕ → List ℕ
  | [], a, b => [a + b]
  | (i, j) :: roots, a, b =>
      (List.range (min (a / i) (b / j) + 1)).flatMap fun k =>
        (partitionDegrees roots (a - i * k) (b - j * k)).map (k + ·)

def weylDegrees (roots : List (ℕ × ℕ)) (m : ℕ)
    (p r : ℤ) (rho lambdaRho : ℤ × ℤ) : List ℕ × List ℕ :=
  let s (v : ℤ × ℤ) : ℤ × ℤ := (p * v.2 - v.1, v.2)
  let t (v : ℤ × ℤ) : ℤ × ℤ := (v.1, r * v.1 - v.2)
  let degrees (v : ℤ × ℤ) : List ℕ :=
    if rho.1 ≤ v.1 ∧ rho.2 ≤ v.2 then
      partitionDegrees roots ((v.1 - rho.1) / 2).toNat ((v.2 - rho.2) / 2).toNat
    else []
  let orbit := (List.range m).map (fun k => ((t ∘ s)^[k]) lambdaRho)
  (orbit.flatMap degrees, orbit.flatMap (degrees ∘ s))

def weylMultiplicity {R : Type*} [CommRing R] (q : R) (roots : List (ℕ × ℕ))
    (m : ℕ) (p r : ℤ) (rho lambdaRho : ℤ × ℤ) : R :=
  let degrees := weylDegrees roots m p r rho lambdaRho
  (degrees.1.map (q ^ ·)).sum - (degrees.2.map (q ^ ·)).sum

theorem main : ∀ (A : Type) [CommRing A] (q : A),
    weylMultiplicity q [(1, 1), (1, 2)] 4 1 2 (3, 4) (5, 8) =
      q * (1 + q ^ 2) ∧
    weylMultiplicity q [(1, 1), (2, 1), (3, 1), (3, 2)] 6 3 1 (10, 6) (16, 10) =
      q * (1 + q ^ 4) := by
  sorry

end OMA.S_mo_339470
