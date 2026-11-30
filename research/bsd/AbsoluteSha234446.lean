-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The absolute order of the 3-primary Tate–Shafarevich groups of 234446.a1

Let E be y² + xy = x³ − x² − 79x + 289, and let Kₙ be the degree 3ⁿ
layer of the cyclotomic ℤ₃-extension. The preceding certificates give the
ranks 4, 8, 14, 14, …, the finiteness of Sha(E/Kₙ)[3^∞], and the integral
Perrin–Riou main-conjecture equality on the trivial tame branch. We compute
the absolute starting values e₁ = e₂ = 0 for eₙ = v₃(#Sha(E/Kₙ)[3^∞]).
Consequently e₀ = e₁ = 0, and for n ≥ 2 the earlier stable-layer increments give

  eₙ = (3^(n+1) + 45 − 36n)/8 for n even,
  eₙ = (3^(n+1) + 27 − 36n)/8 for n odd.

Here the finite-layer period comparison is made using test points for one
Frobenius eigendirection. The calculation is over the integral lattices at 3.

## Arithmetic leading coefficient

In this section n is 1 or 2, d = 3ⁿ, G = Gal(Kₙ/ℚ), K = (Kₙ)₃, and
B = E(Kₙ) ⊗ ℤ₃. Write M for the 3-adic completion of E(K). The formal
logarithm identifies M with a lattice in K of covolume 3 relative to O_K.
Indeed #E(𝔽₃) = 7, and on a sufficiently deep formal subgroup the logarithm
identifies the filtration with the additive filtration of O_K. Each step has
index 3. The local 3-torsion is trivial by the height-two formal group.
The arithmetic certificate computes the Smith valuations of the global
logarithms in an integral power basis. In each layer they are one 1 and
d−1 zeros. Thus B surjects onto M. Set B₀ = ker(B → M).

Choose an eigenvector ν with [ω,ν] = 1 and φν = β⁻¹ν, where αβ = 3 and
α+β = −3. Let h be the cyclotomic height for the complement generated
by ν. The strict height h|B₀ and the full height h on B are nondegenerate
by the regulator checks below.

We recall the Poitou–Tate and Bockstein factors used in the comparison.
Write Λ = ℤ₃[[γ−1]], with cyclotomic value κ(γ) = 4, and S = γ^d−1.
Use the global Iwasawa cohomology complex with unramified conditions away
from 3 and the full local complex at 3. Its H¹ is free of rank one over Λ.
Write c for a generator and X for its H², the dual fine Selmer group. Its
characteristic power series f is the H² factor of the Perrin–Riou module.
All local components away from 3 have 3-unit geometric Tamagawa order.
At those places the integral unramified condition agrees with the finite
condition and descends in the tower, which is unramified there. At 3 the
absence of local 3-torsion eliminates the extended H⁰ term in the dual
strict condition. At the real places the degree is prime to 3. With these
conditions, Poitou–Tate identifies H² of the relaxed complex with the
dual of the fine group, and identifies its finite-layer H¹ with B. For
the latter assertion, the singular localization at 3 is orthogonal
to the localization of B, which spans the local finite space. Thus the
singular localization is zero. The finite-layer H² is Y, the dual of
the fine group over Kₙ. Indeed localization sends the divisible part of
the usual Selmer group onto M ⊗ ℚ₃/ℤ₃. Hence Y has torsion of order
#Sha(E/Kₙ)[3^∞] and free quotient B₀^∨.
[Perrin–Riou, §3.2 and Appendix A](https://doi.org/10.1080/10586458.2003.10504490)
[Nekovář, Selmer complexes, §§7–8 and 11](https://www.numdam.org/item/AST_2006__310__R1_0.pdf)

Specialization by S gives 0 → ℤ₃[G]cₙ → B → X[S] → 0 and Y = X/SX.
Put C = ℤ₃[G]cₙ and Cˢᵃᵗ = B ∩ (C ⊗ ℚ₃). The map X[S] → X/SX
induces the pairing of B with B₀ on the free quotients. Multiplying
by log₃(κ(γ^d)) = d log₃(4) gives the height in the s parameter. This follows
from the connecting map for multiplication by S followed by reduction
modulo S. The height on the strict factor is independent of the local
splitting. The pairing vanishes on C against B₀ because C consists of
Iwasawa specializations. Nondegeneracy on B₀ therefore gives the
orthogonal decomposition B ⊗ ℚ₃ = (B₀ ⊗ ℚ₃) ⊕ (C ⊗ ℚ₃).
[Wuthrich, Proposition 5.3 and sequence (7.5)](https://www.maths.nottingham.ac.uk/plp/pmzcw/download/fine.selmer.pdf)

Let a = v₃([M:loc C]) and a₀ = v₃([M:loc Cˢᵃᵗ]). The projection of
B to B₀ ⊗ ℚ₃ has index 3^a₀ over B₀, by the surjection B → M, and
the torsion of X[S] has length a−a₀. If R₀ is the strict height
determinant and e = eₙ, the leading coefficient of the norm of f, in
the direction κˢ, has valuation v₃(R₀)−a₀+e−(a−a₀)=v₃(R₀)+e−a.
Here the Euler characteristic of X[S] → X/SX gives the leading term
in S, and changing variables to S = 4^(ds)−1 scales its leading term
by (d log₃(4))^rank(B₀). The determinant calculation includes finite
submodules since the kernel and cokernel of S on a finite module have
the same order. The norm is the product of f on the characters of G.

## Periods in the local derivative

Pair the vector Perrin–Riou regulator of c with ν to obtain the
scalar Coleman map for α. The interpolation values and uniqueness
of distributions of order less than 1 give this identification.
In the trace-dual formula for the map, the local test
point at level n has χ-resolvent τ(χ)/α^m for a character of conductor
3^m > 1 and (1−α⁻¹)(1−β⁻¹)⁻¹ for the trivial character. These are the
resolvents of the logarithms of the test points. The trace in the
local cup product is the trace from K to ℚ₃. We normalize each output
by α^m at a ramified character and by (1−α⁻¹)⁻¹(1−β⁻¹) at the trivial
character.
[Burns–Kurihara–Sano, equations (6.3.1)–(6.3.2)](https://arxiv.org/abs/1910.07404)

For the first-order comparison over Kₙ, restrict the Iwasawa modules
to the subgroup generated by γ^d. The local cyclotomic kernel is the
same over K as over ℚ₃, so the local (φ,Γ)-module is the same with the
restricted action. At each coset σ of
that subgroup, the Coleman map is the cup product with the corresponding
translate of the trace-compatible test class. Modulo S it is the cup
product over K with the test class at level n. Since cₙ is in B, its
image in the quotient of the local (φ,Γ)-module by the line for ν is
zero in H¹. Modulo S² this image is therefore S times its local
derivative. The quotient has H⁰ = 0 at K because its Frobenius
eigenvalue has nonzero valuation. The derivative is well defined.
Reduction of the test class modulo S suffices for its cup product with
this derivative. By compatibility of the connecting maps of the
global and local Selmer complexes, that cup product on a localized
global point b is h(cₙ,b). This is the diagram argument of the
abstract Rubin formula, applied to the subgroup generated by γ^d.
The conversion from the S derivative to the s derivative is again
multiplication by d log₃(4).
[Burns–Kurihara–Sano, §5.1.2 and §6.4.1](https://nms.kcl.ac.uk/david.burns/web_page/katozeta.pdf)

After the character normalization, the test vector has logarithms
given by the conjugates of

  bₙ = 3^(-n) + ∑_(j=1)^n 3^(j−n)(ζ_(3^(j+1)) + ζ_(3^(j+1))⁻¹).

Its trivial resolvent is 1. A character of conductor 3^(j+1) sees only
the j-th summand. That summand gives the Gauss sum since the factor
3^(j−n) cancels the number of lifts from G_j to G. Thus the normalized
local derivative is the matrix of h restricted to C and to lifts of
the conjugates of bₙ, with entries h(σcₙ,b_τ) where loc(b_τ) = τbₙ.
The lifts are taken over ℚ₃ and the matrix is independent of them.
Character diagonalization identifies its determinant with the product
of the normalized first derivatives, up to sign. It uses the same
Fourier change of basis in the domain and range. In both layers the
determinant of the scaled conjugates 3ⁿbₙ in the integral power basis
has absolute value 3^(nd). Consequently the unscaled test basis has
the covolume of O_K, which is one power of 3 smaller than that of M.
Equivalently the square of the embedding determinant has the same
valuation as the discriminant by τ(χ)τ(χ⁻¹) = 3^m.

Writing R for the full height determinant, the valuation of the
product of the normalized first derivatives of the Coleman map of c
is v₃(R)−v₃(R₀)+a−1. In the orthogonal complement of B₀ the first
lattice changes by a from M to loc C and the second changes by −1
from M to the test basis. Multiply this determinant by the leading
coefficient of the norm of f computed above. The result is the
valuation e + v₃(R) − 1. The main-conjecture equality identifies it
with the product of the normalized analytic Taylor coefficients.

## The two finite-layer comparisons

Put F = 3φ and write analytic vectors in (ω,Fω). For the ν-eigenline
projection the vector (a,b) maps to a+βb, since [ω,ν]=1 and
[Fω,ν]=β. Evaluate the leading Taylor coefficient at each character.

- At the trivial character the earlier Euler-corrected vector has
  valuation 6 in the eigenline projection. The normalization used
  above keeps the factor (1−α⁻¹)(1−β⁻¹)=7/3, so the value is 5.
- At each conductor-9 character φ⁻² takes the quadratic coefficient
  to (27(1+ζ),0) modulo 81. The projection has valuation 3.
  The s parameter multiplies by a square of log₃(4), giving 5.
- At each conductor-27 character, write t=ζ−1 with order(ζ)=9. The
  coefficients of the first derivative after applying φ⁻³, in the
  basis of powers of t modulo 81, are (54,27,0,27,54,72) and
  (72,9,27,45,45,33). Since v₃(t)=1/6, the unique smallest terms
  have valuations 17/6 and 11/6. Thus a+βb has valuation 7/3,
  and the s parameter raises it to 10/3.

The product valuations are 15 through K₁ and 35 through K₂. To
compute the arithmetic side, let H be the height matrix for η=xω
and let U be the matrix of trace pairings of the formal logarithms.
Writing ν=η+qω gives H−qU, where q=(α−F₂₂)/F₂₁. This follows
from the difference of the heights for two Hodge splittings. The
certificate computes the norm determinant of F₂₁H−(α−F₂₂)U by
representing multiplication on the basis (1,α). Two integral Smith
computations certify v₃(R)=16 over K₁ and v₃(R)=36 over K₂. The
strict determinants have valuations 15 and 20 in that order. The
height series and its tail bound are those of ShaGrowth234446.lean.
For the logarithm, the coefficient of t^k has valuation at least
−v₃(k), so the tail from degree 324 vanishes modulo 3²⁵ on all inputs.
The Smith pivots of the logarithms have valuations at most 1. Adjusting
the computed kernel vectors to the exact kernel changes the height
matrix by a multiple of 3²⁰, the modulus of the strict determinant check.
Consequently e₁=15−16+1=0 and e₂=35−36+1=0.
[Besser, comparison of Coleman–Gross and Nekovář heights](https://arxiv.org/abs/math/0209006)

## The successive quotients

Write Aₙ = Sha(E/Kₙ)[3^∞]. Restriction is injective from K₂ onward,
as proved in ShaGrowth234446.lean. For n ≥ 3, let Qₙ = Aₙ/res(Aₙ₋₁).
If g generates Gal(Kₙ/ℚ), the group-ring element
1+g^(3^(n−1))+g^(2·3^(n−1)) acts by restriction after corestriction.
It therefore annihilates Qₙ. In particular Qₙ is a module over the
discrete valuation ring ℤ₃[ζ_(3^n)]. Its length in that ring is
eₙ−eₙ₋₁, because the residue field has order 3. The length is less
than the ramification index 2·3^(n−1). A finite module of length l
over a discrete valuation ring is killed by the l-th power of its
uniformizer. Since 3 is associated with the ramification-index power,
it kills Qₙ. Thus Qₙ ≃ (ℤ/3ℤ)^(eₙ−eₙ₋₁). In particular A₁, A₂ and A₃
are trivial, and A₄ ≃ (ℤ/3ℤ)^18. For n ≥ 3, Aₙ is killed by 3^(n−3).

## The signed functions and the fine characteristic ideal

The two signed functions Z₁(T),Z₂(T) have greatest common divisor
T^4(T²+3T+3) up to a unit. With the matrices of Cyclotomic234446.lean,
Sprung's interpolation identifies their pair with the limit of
Zₙ = WₙHₙ⁻¹ after the constant change of coordinates of determinant 1
in his notation 3.7. Divisibility by T^4
follows from the order at zero and the invertibility of H there over
ℚ₃. At T=ζ₃−1 the logarithm matrix has determinant with a simple
zero. The vector L has order two, so both signed functions vanish
there and are divisible by T²+3T+3 in Λ.
[Sprung, §4 and Theorem 6.12](https://arxiv.org/abs/0903.3419)

The congruence Z−Z₈ ∈ T Λ² adj(H₈) determines both signed functions
modulo (27,T^18). In that truncation the adjacent pairs of adjugates
with indices 3 through 8 each contribute a factor of 3, since modulo
3 every one of those adjugates is the same square-zero matrix.
Write U₁,U₂ for the quotients by T^4(T²+3T+3). If f is a quotient
input after dividing by T^4, its coefficients satisfy
u_j=f_(j+2)−3u_(j+1)−3u_(j+2). Applying the recurrence twice more gives
the residues of U₁ and U₂ modulo (27,T^7), respectively
(18,9,18,21,3,21,22) and (24,15,17,12,9,8,5).
The distinguished factor of U₂ is an Eisenstein quadratic because
the constant coefficient has valuation 1 and the first unit is in
degree 2. Any root of that factor has valuation 1/2. At those roots
the constant coefficient of U₁ is uniquely minimal, with valuation 2.
This proves that the quotients are coprime.

The arithmetic generator is f times the local regulator of c, whose
signed Coleman coordinates are integral. Main-conjecture equality
therefore makes f divide the signed greatest common divisor. The fine
corank over ℚ is three. The rational strict determinant has valuation
five and is nonzero, so the exponent of T in f is exactly three by
the Bockstein comparison. Over K₁ the fine corank is five, which forces
the remaining factor T²+3T+3 by specialization. The characteristic
ideal of the dual fine Selmer group is thus (T³(T²+3T+3)).

In fact X ≃ ℤ₃[C₃] ⊕ ℤ₃², with the action on the last two summands
trivial. To see this, let X_fin be the finite ℤ₃-torsion of X. The
natural map to the fine group in degree 9 identifies X/ω₂X with a free
ℤ₃-module of rank five, since the degree-nine localization is surjective
and the 3-primary Sha there is trivial. Here ω_j=(1+T)^(3^j)−1. The
two rational characteristic factors are semisimple. The trivial
factor has exponent three and fixed dimension three, and the factor
T²+3T+3 has exponent one. Hence ω₁X ⊂ X_fin. The torsion-free quotient
at level 2 gives X_fin=ω₂X=Φ_(9)(1+T)ω₁X. Since Φ_(9)(1+T) belongs to
the maximal ideal of Λ, Nakayama gives X_fin=0. The Λ-action on X then
factors through ℤ₃[C₃]. The image TX is a rank-one lattice over
ℤ₃[ζ₃], and X/TX is free ℤ₃ of rank three by fine control over ℚ.
Choose x with Tx a generator of TX over ℤ₃[ζ₃]. Its class in X/TX
is primitive, since divisibility by 3 would put Tx in (ζ₃−1)TX.
The orbit module of x is the regular ℤ₃[C₃]-lattice. Lift two
complementary basis vectors of X/TX and subtract regular-module
vectors with the same T-images. The two adjusted lifts are fixed
and yield the displayed direct sum.

The companion PARI/GP script regenerates the logarithms, regulators and
periods and checks the exact determinants. Lean checks the coefficient
arithmetic and the conversion of the stable differences to absolute
orders. The Python script accepts the level-eight coefficient certificate
from cubic_supersingular_precision_234446.py and checks the signed
quotients. The two exact complex vanishing statements in the earlier
certificates stay open here.
-/

namespace LeftToSolve.BSD

private def shiftedResidues234446 (row : List ℤ) : List ℤ :=
  (List.range row.length).map fun k ↦
    ((List.range row.length).map fun j ↦ row[j]! * (Nat.choose j k : ℤ)).sum % 81

theorem conductor27ShiftedResidues234446 :
    shiftedResidues234446 [63,9,9,45,18,72] = [54,27,0,27,54,72] ∧
    shiftedResidues234446 [57,75,75,33,42,33] = [72,9,27,45,45,33] := by decide

theorem conductor27TaylorValuations234446 :
    ([18,19,26,21,22,17] : List ℕ).foldl min 100 = 17 ∧
    ([12,13,20,15,16,11] : List ℕ).foldl min 100 = 11 ∧
    11 + 3 < (17 : ℕ) := by decide

theorem shaStartingValues234446 (e₁ e₂ : ℤ)
    (hcubic : 5 + 2 * 5 = e₁ + 16 - 1)
    (hninth : 3 * (5 + 2 * 5) + 6 * 10 = 3 * (e₂ + 36 - 1)) :
    e₁ = 0 ∧ e₂ = 0 := by omega

private def shaNumerator234446 (n : ℕ) : ℤ :=
  (3 : ℤ) ^ (n + 1) + (if n % 2 = 0 then 45 else 27) - 36 * (n : ℤ)

theorem shaNumeratorAtTwo234446 : shaNumerator234446 2 = 0 := by decide

theorem shaNumeratorDifference234446 (n : ℕ) :
    shaNumerator234446 (n + 1) - shaNumerator234446 n =
      2 * ((3 : ℤ) ^ (n + 1) - (if (n + 1) % 2 = 0 then 9 else 27)) := by
  by_cases he : n % 2 = 0
  · have ho : (n + 1) % 2 ≠ 0 := by omega
    simp [shaNumerator234446, he, ho, pow_succ, Nat.cast_add]
    ring
  · have ho : (n + 1) % 2 = 0 := by omega
    simp [shaNumerator234446, he, ho, pow_succ, Nat.cast_add]
    ring

theorem shaFirstAbsoluteOrders234446 :
    (([2,3,4,5,6,7,8] : List ℕ).map shaNumerator234446) =
      ([0,0,144,576,2016,6336,19440] : List ℤ) := by decide

theorem absoluteOrdersFromIncrements234446 (e : ℕ → ℤ) (h₂ : e 2 = 0)
    (step : ∀ n ≥ 2, 4 * (e (n + 1) - e n) =
      (3 : ℤ) ^ (n + 1) - (if (n + 1) % 2 = 0 then 9 else 27)) :
    ∀ n ≥ 2, 8 * e n = shaNumerator234446 n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [h₂, shaNumeratorAtTwo234446]
  | succ n hn inductionHypothesis =>
    have hstep := step n hn
    have numeratorStep := shaNumeratorDifference234446 n
    omega

theorem shaQuotientLengthBelowRamification234446 (n : ℕ) (length : ℤ)
    (h : 4 * length = (3 : ℤ) ^ (n + 1) - (if (n + 1) % 2 = 0 then 9 else 27)) :
    length < 2 * (3 : ℤ) ^ n := by
  have positivePower : 0 < (3 : ℤ) ^ n := pow_pos (by decide) _
  rw [pow_succ] at h
  split at h <;> omega

private def signedQuotientResidue234446 (f : List ℤ) (j : ℕ) : ℤ :=
  (f[j + 2]! - 3 * (f[j + 3]! + f[j + 4]!) +
    9 * (f[j + 4]! + 2 * f[j + 5]! + f[j + 6]!)) % 27

theorem signedQuotientResidues234446 :
    (List.range 7).map (signedQuotientResidue234446
      [0,0,18,18,9,12,24,6,13,21,0,4,9,3]) = [18,9,18,21,3,21,22] ∧
    (List.range 7).map (signedQuotientResidue234446
      [18,9,12,21,26,9,21,2,8,8,26,6,15,8]) = [24,15,17,12,9,8,5] := by decide

#print axioms conductor27ShiftedResidues234446
#print axioms conductor27TaylorValuations234446
#print axioms shaStartingValues234446
#print axioms shaNumeratorAtTwo234446
#print axioms shaNumeratorDifference234446
#print axioms shaFirstAbsoluteOrders234446
#print axioms absoluteOrdersFromIncrements234446
#print axioms shaQuotientLengthBelowRamification234446
#print axioms signedQuotientResidues234446

end LeftToSolve.BSD
