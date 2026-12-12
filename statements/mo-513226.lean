import Mathlib

/-!
# Recognizing split Jacobian reductions in a single torsion field per interval

Source: https://mathoverflow.net/questions/513226 (user593219)
Credit: @asternberg

For good primes p≤X put B=⌈2√X⌉. Use a common modulus M, prime to
the primes being tested, with M>(2B)^g. Frobenius on the M-torsion of
the fixed Jacobian determines the real Weil polynomial F modulo M
by the triangular identity P(T)=T^g F(T+p/T). Here P is the ordinary
degree-2g characteristic polynomial. Write F=∏(T−xᵢ) with |xᵢ|≤2√p.

A split reduction is characterized by agreement modulo M with the
product of linear factors at g integers in [−B,B]. For the supersingular
power test use the constant list with trace divisible by p. For p≥5
that trace can only be zero. This is a finite Frobenius-set description
for each interval. In fact the lift below recovers the exact multiset.

We also give the second point-count test. For p≥5 the deficit from
the upper Weil bound over 𝔽_(p²) is the sum of the squared real roots.
Finally the character sum for y²=x³−x vanishes at p≡3 mod 4, so neither
prime set can in general be bounded even for a single fixed curve.
-/

namespace OMA.S_mo_513226

open Polynomial

noncomputable def linearProd {K : Type} [CommRing K] (xs : List K) : K[X] :=
  (xs.map (fun t => X - C t)).prod

theorem main :
    (∀ (B M : ℕ) (P : ℤ[X]) (x : List ℝ) (y : List ℤ),
      1 ≤ B → x.length = y.length → (2*B)^x.length < M →
      P.map (Int.castRingHom ℝ) = linearProd x →
      (∀ r ∈ x, |r| ≤ (B:ℝ)) → (∀ t ∈ y, t.natAbs ≤ B) →
        (P.map (Int.castRingHom (ZMod M)) =
          (linearProd y).map (Int.castRingHom (ZMod M)) ↔
          x.Perm (y.map (Int.castRingHom ℝ)))) ∧
    (∀ (x : List ℝ) (a : ℝ), ((x.map (fun r => (r-a)^2)).sum = 0 ↔
          x = List.replicate x.length a)) ∧
    ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      (∑ x : ZMod p, quadraticChar (ZMod p) (x^3-x)) = 0 := by
  sorry

end OMA.S_mo_513226
