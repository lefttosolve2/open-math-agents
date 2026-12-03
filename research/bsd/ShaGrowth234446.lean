-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Supersingular Tate–Shafarevich growth for 234446.a1

Let E be the curve y² + xy = x³ − x² − 79x + 289, and let Kₙ be the
degree 3ⁿ layer of the cyclotomic ℤ₃-extension of ℚ. The earlier
Cyclotomic234446.lean establishes ranks 4, 8, 14, 14, … and the
integral supersingular main-conjecture equality on the trivial tame
branch. In this file we give a new certificate at the cubic
characters. It proves that Sha(E/Kₙ)[3^∞] is finite for every n.
The integral Mordell–Weil group stabilizes at K₂. Put
eₙ = v₃(#Sha(E/Kₙ)[3^∞]). For every n ≥ 3,
the exact difference eₙ − eₙ₋₁ is (3ⁿ − 27)/4 for n odd
and (3ⁿ − 9)/4 for n even.

## The quadratic coefficient at conductor 9

Retain the notation Y = 1+T and Θₙ(Y) for the Mazur–Tate elements.
Let Φᵢ = Φ_(3^i)(1+T), Ωₙ = (1+T)^(3^n)−1, and put
Aᵢ = [[−3,Φᵢ],[−1,0]], A = Aᵢ(0), Hₙ = A₁⋯Aₙ.
Write Wₙ = (Θₙ,ΦₙΘₙ₋₁), Zₘ = Wₘ Hₘ⁻¹ and
B(x,y) = xω−yφω. The earlier construction gives integral
polynomial rows Zₘ and, for m ≥ n, the congruence
ZₘHₙ−Wₙ = Ωₙ Jₘ with Jₘ integral. The finite approximant is
Lₘ(T) = B(Wₘ A^(−m−1)) = φ^(m+1) B(Wₘ).

Let ζ have order three, and evaluate derivatives at T = ζ−1.
Since Θ₁ = 0, Wₘ(ζ−1) = 0 for m ≥ 1. The two order-three
characters have the same order of vanishing since they are
3-adically conjugate. The sum of the orders at the characters
of K₁ is at least the corank of its 3-primary Selmer group by
Kato and Perrin-Riou. The order at the trivial character is
four and the algebraic rank over K₁ is eight, so the order at
each order-three character is at least two. In particular
both L(ζ−1) and L'(ζ−1) vanish exactly.
[Perrin-Riou, Theorem 3.2 and Proposition 4.6](https://arxiv.org/abs/math/0109227)

For a function X write X^[2] = X''/2. Fix n ≥ 2 and factor
Wₘ = Vₘ Qₙ,ₘ with Vₘ = ZₘHₙ and Qₙ,ₘ = Aₙ₊₁⋯Aₘ.
At ζ−1 the latter product equals A^(m−n) and Vₘ = 0.
The derivative Vₘ' tends to zero because
Lₘ' = B(Vₘ' A^(−n−1)) tends to L' = 0.
The matrices Qₙ,ₘ' A^(−m−1) are bounded as m grows. Their
series of differences has i-th term
A^(i−n−1) Aᵢ' A^(−i−1), where v₃(Aᵢ') ≥ i and
3A⁻² is integral. Thus the term involving Vₘ' in the
quadratic coefficient of Lₘ tends to zero.

The coefficients Ωₙ'(ζ−1) and Ωₙ^[2](ζ−1) are
3ⁿζ⁻¹ and binom(3ⁿ,2)ζ⁻², both of valuation n. Hence
Vₘ^[2]−Wₙ^[2] is an integral row divisible by 3ⁿ at the
root. In the basis (ω,Fω), F = 3φ, one has 3φ integral
and 3φ² = −I−3φ. Applying φ⁻² to the preceding comparison
shows that φ⁻² L^[2] agrees with φ^(n−1) B(Wₙ^[2])
modulo 3^(n−ceil(n/2)). In the second coordinate of
Wₙ^[2], one can replace ΦₙΘₙ₋₁ by 3Θₙ₋₁ for this
congruence. The degree-zero term in Θₙ₋₁ vanishes there,
and the mixed term contains Φₙ' = 3ⁿζ⁻¹ and loses at
most ceil(n/2) powers of 3 in the change of basis.
Convergence of the Taylor coefficients also follows from
the modular-symbol distribution: the degree-one and
degree-two binomial weights at ζ differ by multiples of
3ᵐ on refining the representatives modulo 3ᵐ, whereas
the denominators of the distribution grow like 3^(m/2).

At n = 8 the modulus is 81. Direct rounding of the Fourier
intervals at denominator 19683 recovers the symbols there.
The reductions of Θ₈^[2] and Θ₇^[2] modulo ζ²+ζ+1,
in the basis (1,ζ), are (1487794230,3646127034) and
(−189742662,−382898502). Applying the Frobenius matrix as
above gives
φ⁻² L^[2](ζ−1) ≡ 27(1+ζ)ω mod 81.
Since 1+ζ is a 3-adic unit, the quadratic coefficient is
nonzero. The previously checked order at each conductor-27
character is one, and the orders at all later characters
are zero. Thus the sum of the analytic 3-adic orders is
4, 8, 14, 14, … in the successive layers. The rank already
reaches this upper bound. Consequently the 3-primary Selmer
corank equals the Mordell–Weil rank throughout, which is
equivalent to finiteness of the 3-primary Sha at each layer.

## Integral stability

Reduction at the unique prime over 3 gives the group of
order 7 over 𝔽₃, so any prime-to-3 torsion over any Kₙ has
order dividing 7. A place over 5 has residue degree 3ᵏ
for some k ≥ 0. The Frobenius polynomial at 5 is
X² + 4X + 5, and the companion matrix M has
#E(𝔽_(5^(3^k))) = det(1−M^(3^k)).
The cube orbit of M modulo 21 has a first term and a
four-element cycle. The five determinants are 10, 4, 13, 10,
and 1 modulo 21, all prime to 3 and 7. This excludes both
3- and 7-torsion by reduction at 5. Hence every E(Kₙ) is
torsion-free. For n ≥ 2 the subgroup E(K₂) has finite
index in E(Kₙ) by equality of ranks. A nonzero multiple
of every point is fixed by Gal(Kₙ/K₂), so the point itself
is fixed by torsion-freeness. Thus E(Kₙ)=E(K₂), and the
compact 3-Selmer lattice is the same for all n ≥ 2.

## Exact increments

At a primitive 3ⁿ-th root ξ for n ≥ 3, the analytic vector
is Θₙ(ξ) φ^(n+1)ω. The arithmetic vector has the same
valuation along this line by the main-conjecture equality.
The least coefficient degree λₙ modulo 3 in Θₙ(1+T)
satisfies λ₃=14, λ₄=32, and λₙ₊₂=λₙ+2·3ⁿ. Since
λₙ < 2·3^(n−1), the term of degree λₙ is uniquely
minimal at T=ξ−1, whose valuation is 1/(2·3^(n−1)).
The sum of the valuations of the Θₙ(ξ) over all such
ξ is therefore exactly λₙ.

Use the comparison in the proof of Perrin-Riou's
Theorem 6.1 with each successive pair of layers starting
at K₂. It compares the leading term with the arithmetic
period vector along the same interpolation lines on the
new characters. The compact Selmer lattice has rank 14
and is already constant. The height pairing is multiplied
by 3 on passing to the next layer, and the Tamagawa factors
are 3-units. Indeed the bad primes are unramified and
semistable of geometric component orders 2 and 1. The
local Euler factor at 3 is constant because the residue
field is still 𝔽₃. There is no local 3-torsion at 3.
The formal group has height two, and the linear and
degree-nine terms of [3] have valuations 1+v and 9v on a
parameter of valuation v > 0. All terms in between have
coefficients divisible by 3. Cancellation would require
v=1/8, which is impossible in ramification degree 3ⁿ. Thus eₙ−eₙ₋₁ = λₙ−14. The recurrence
gives λₙ = (3ⁿ−3)/4 + 8 for odd n and (3ⁿ−1)/4 + 12
for even n. This yields the stated increments, starting
0, 18, 54, 180, 540. In particular e₄ ≥ 18. For m ≥ n ≥ 2, restriction on
Sha is injective. Its kernel lies in H¹(Gal(Kₘ/Kₙ),E(Kₘ)),
which vanishes for a finite group acting trivially on a
torsion-free abelian group. Thus on the 3-primary groups
the restriction from K₂ to K₃ is an isomorphism.
[Perrin-Riou, Section 6](https://doi.org/10.1080/10586458.2003.10504490)

The complex vanishing of L''(E,1) remains separate from
these arithmetic conclusions. This increment formula uses
the valuation e₂ as its starting value.

## Saturation and the height determinants in the first layers

The first six conjugates of the new point over K₂, together with
the eight points of the cubic layer, form a 3-saturated basis.
At 379, 433, 487 and 701 the program verifies fourteen
degree-one projections onto groups of order 3 whose matrix
has determinant 1 modulo 3. The saturated height determinants
for the complement generated by η = xω have valuations 16
over K₁ and 43 over K₂.

For the height calculation let Q = [14]P, which has smooth
reduction at the bad primes and reduces to infinity at 3.
If t = −x(Q)/y(Q), write S(t) = log(σ(t)/t) for Bernardi's
sigma function in the η direction. Its exact power series is
the primitive of −1/t − a(t)(∫b(t)dt+1/2), where ω = a(t)dt
and η = b(t)dt. With d(x(Q)) the integral denominator ideal
of x(Q), the cyclotomic height in this normalization is
(log₃ N d(x(Q)) − 2 log₃ N(t) − 2 Tr S(t))/14².
The logarithms use log₃(3)=0. The denominator ideal comes
from non-3 local intersections, and the trace comes from
the cyclotomic norm on the 3-adic local height. The formula
agrees over ℚ with the first coordinate of PARI's height.
[Stein–Wuthrich, Section 4](https://wstein.org/papers/mcom2649-iwasawa-alg.pdf)
[Mazur–Stein–Tate, Sections 2.4 and 2.8](https://wstein.org/papers/pheight/pheight.pdf)

For j ≥ 1 the coefficient of tʲ in S has valuation at least
−2 floor(log₃(j+1)). This comes from the two integrations
of series with integral coefficients apart from the leading
Laurent term of b. The argument t has valuation at least
1/9. Consequently the tail starting at degree 324 has
valuation at least 26. Using matrix entries modulo 3²⁵,
the independent integer Smith computations give elementary
divisor valuations [3,2,2,2,2,2,2,1] in the cubic layer and
[5,4,4,4,4,4,3,3,3,2,2,2,2,1] in the degree-nine layer.
These calculations certify the regulators in the chosen height
normalization.

For the analytic comparison, the ω-coordinate of Fω in the
basis (ω,η) is 69 modulo 81. At conductor 27, projecting the
previous Frobenius-normalized coefficient to the ω-coordinate
in that basis gives, with ζ now of order nine,
27+54ζ³ ≡ 54(ζ−1)³ mod 81. This has valuation 7/2.
The change from T to the character parameter adds one power
of 3 for each Taylor degree. In the separately normalized
directions the scalar leading valuations are 6 at the trivial
character with its Euler correction, 5 at each conductor-9
character, and 9/2 at each conductor-27 character. They sum
to 16 and 43 through the first and second layers. Determining
the absolute starting value e₂ requires matching these
separate normalizations with the finite-layer period determinant.

## The complex cubic twists

The prior directed Mellin quadrature proves that for a primitive
character χ modulo 9 the completed central derivative has absolute
value < 10⁻²³ and the real part of the completed second derivative
for one choice of χ is > 72000. The other character is its complex
conjugate. By Θ₁ = 0 the central value vanishes exactly.
Write Λχ(1+z)=a₁z+a₂z²+⋯ so that |a₂|>36000.
For |z|=1, the two folded Mellin integrals and the Hasse bound give
|Λχ(1+z)| ≤ 4·703²·702². In fact the normalized twist has
a=2π/(9√234446)>1/702, and the two integrals are bounded
using |t^z|,|t^(−z)|≤t and ∫₀^∞ t exp(−t/702)dt=702².
All Taylor coefficients are bounded by this same constant B.

At r = 10⁻²⁷, the sum 10⁻²³+B r²/(1−r) is smaller than
36000r. By Rouché, Λχ(1+z)/z has one zero counting multiplicity
inside |z|<r, so L(E,χ,s) has exactly two zeros there.
If the derivative is nonzero, the extra zero is simple and
lies on Re(s)=1. The functional equation sends z to
−conj(z) for zeros of this same twist, and the extra zero
is unique. An exact zero derivative would place both zeros
at the center. Since the six conductor-27 twists have simple
complex zeros and all deeper twists have nonzero central values,
weak BSD over Kₙ for n≥2 reduces to the original untwisted
second derivative and the primitive cubic first derivative
both vanishing exactly.

## Reproduction

Generate the Fourier JSON from PARI/GP using
print(ellan(ellinit([1,-1,0,-79,289]),31492800)).
Run supersingular_234446.py with that input and an output
JSON. Then run cubic_supersingular_precision_234446.py
with the same Fourier JSON, the previous output, and the
new output path. The finite arithmetical checks below use
the remainders output by these programs. Run gp -fq
tower_regulators_234446.gp for the additional saturation and
regulator checks.
-/

namespace LeftToSolve.BSD

theorem fixedOfPositiveMultiple {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    (σ : A ≃+ A) (x : A) (m : ℕ) (hm : m ≠ 0)
    (h : σ (m • x) = m • x) : σ x = x := by
  exact nsmul_right_injective hm (by simpa only [map_nsmul] using h)

private def affineCount (q : ℕ) : ℕ :=
  1 + ((List.range q).flatMap fun x ↦ (List.range q).filter fun y ↦
    let x : ℤ := x
    let y : ℤ := y
    (y^2+x*y-x^3+x^2+79*x-289) % (q : ℤ) == 0).length

theorem torsionReductionCounts234446 : affineCount 3 = 7 ∧ affineCount 5 = 10 := by
  decide +kernel

private abbrev ResidueMatrix := Matrix (Fin 2) (Fin 2) (ZMod 21)

private def frobenius5 : ResidueMatrix := !![0,16; 1,17]
private def cube1 : ResidueMatrix := !![20,8; 11,18]
private def cube2 : ResidueMatrix := !![0,10; 19,8]
private def cube3 : ResidueMatrix := !![8,20; 17,3]
private def cube4 : ResidueMatrix := !![0,4; 16,20]

private def cubeOrbit : List ResidueMatrix := [frobenius5,cube1,cube2,cube3,cube4]

private theorem cubePreservesOrbit (M : ResidueMatrix) (h : M ∈ cubeOrbit) :
    M^3 ∈ cubeOrbit := by
  simp only [cubeOrbit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> subst M <;> decide +kernel

private theorem frobeniusPowerInOrbit (k : ℕ) : frobenius5^(3^k) ∈ cubeOrbit := by
  induction k with
  | zero => simp [cubeOrbit]
  | succ k hk =>
      rw [pow_succ (3 : ℕ), pow_mul]
      exact cubePreservesOrbit _ hk

theorem cyclotomicReductionCoprime234446 (k : ℕ) :
    (Matrix.det (1-frobenius5^(3^k))).val.Coprime 21 := by
  have h := frobeniusPowerInOrbit k
  simp only [cubeOrbit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> rw [h] <;> decide +kernel

private def applyPhi (n : ℕ) (P : ℚ × ℚ) : ℚ × ℚ :=
  (List.replicate n ()).foldl (fun (u,v) _ ↦ (-v,u/3-v)) P

theorem cubicSecondTaylor234446 :
    applyPhi 7 (1487794230,189742662) = (7027506,-11340324) ∧
    applyPhi 7 (3646127034,382898502) = (14181426,-30832488) ∧
    ((7027506 : ℤ) % 81, (14181426 : ℤ) % 81) = (27,27) ∧
    ((-11340324 : ℤ) % 81, (-30832488 : ℤ) % 81) = (0,0) := by
  decide +kernel

def lambdaAtThree (n : ℕ) : ℕ :=
  if n%2=0 then (3^n-1)/4+12 else (3^n-3)/4+8

def shaGrowthAtThree (n : ℕ) : ℕ :=
  if n%2=0 then (3^n-9)/4 else (3^n-27)/4

theorem lambdaAtThreeInitial : lambdaAtThree 3 = 14 ∧ lambdaAtThree 4 = 32 := by
  decide +kernel

theorem lambdaAtThreeRecurrence (n : ℕ) (hn : n ≥ 3) :
    lambdaAtThree (n+2) = lambdaAtThree n + 2*3^n := by
  have hp : 3^(n+2) = 9*3^n := by
    rw [pow_add, mul_comm]
    rfl
  have hb : 27 ≤ (3 : ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hn
  have hparity : (n+2)%2 = n%2 := by omega
  unfold lambdaAtThree
  rw [hparity, hp]
  split <;> omega

theorem lambdaAtThreeMinusRank (n : ℕ) (hn : n ≥ 3) :
    lambdaAtThree n - 14 = shaGrowthAtThree n := by
  have hb : 27 ≤ (3 : ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hn
  unfold lambdaAtThree shaGrowthAtThree
  split <;> omega

theorem firstShaIncrements234446 :
    (List.range 5).map (fun k ↦ shaGrowthAtThree (k+3)) = [0,18,54,180,540] := by
  decide +kernel

theorem ninthProjectedResidue234446 :
    ([63,9,9,45,18,72] : List ℤ).zipWith
      (fun a b ↦ (a+69*b)%81) [57,75,75,33,42,33] = [27,0,0,54,0,0] ∧
    ((27+54 : ℤ)%81, (54*3 : ℤ)%81, (54*3 : ℤ)%81, (54 : ℤ)%81)
      = (0,0,0,54) := by
  decide +kernel

theorem cubicComplexRoucheComparison :
    (1 : ℚ)/10^23 +
      (4*703^2*702^2 : ℚ) * ((1 : ℚ)/10^27)^2 / (1- (1 : ℚ)/10^27)
      < (36000 : ℚ)/10^27 := by
  norm_num

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.fixedOfPositiveMultiple
#print axioms LeftToSolve.BSD.torsionReductionCounts234446
#print axioms LeftToSolve.BSD.cyclotomicReductionCoprime234446
#print axioms LeftToSolve.BSD.cubicSecondTaylor234446
#print axioms LeftToSolve.BSD.lambdaAtThreeInitial
#print axioms LeftToSolve.BSD.lambdaAtThreeRecurrence
#print axioms LeftToSolve.BSD.lambdaAtThreeMinusRank
#print axioms LeftToSolve.BSD.firstShaIncrements234446
#print axioms LeftToSolve.BSD.cubicComplexRoucheComparison
#print axioms LeftToSolve.BSD.ninthProjectedResidue234446
