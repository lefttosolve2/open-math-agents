-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# The cyclotomic 3-tower of 234446.a1 and its supersingular prime

Let E be the curve y² + xy = x³ − x² − 79x + 289 of conductor 234446.
Write Kₙ for the degree 3ⁿ subfield of ℚ(ζ_(3^(n+1))). The rank is 4
over ℚ, 8 over K₁ and 14 over every Kₙ with n ≥ 2. The 5-primary
Tate–Shafarevich group is finite at every layer. Over ℚ the 3-primary
Tate–Shafarevich group is trivial, and the supersingular cyclotomic
main-conjecture equality of Perrin-Riou holds for the trivial tame
branch. These results use the finite certificates below and the
classical implications detailed here.

## The lower bounds for rank

On K₁ let u = ζ₉ + ζ₉⁻¹, with u³ − 3u + 1 = 0. Four points with
coordinates in ℤ[u] appear in the theorem below. Under each of the
eight indicated degree-one reductions of K₁, the cardinality of
E(𝔽_q) has 3-adic valuation one. Multiply the four given rational
points and the four new points by #E(𝔽_q)/3 and take their coordinates
in the resulting cyclic group of order three. The eight character
rows form a matrix of determinant 2 modulo 3. In particular the
eight points are independent modulo 3E(K₁).

On K₂ let t = ζ₂₇ + ζ₂₇⁻¹, so t³ − 3t = u. The program verifies that
53 and 269 split in K₂ and that their reduction groups have orders
64 and 287. These coprime orders also exclude torsion of residue
characteristics 53 and 269 using the other prime. Thus E(K₂) has
trivial torsion. The x-coordinate of the additional point below has
degree 8 in t with nonzero leading coefficient, whereas all elements
of K₁ are polynomials of degree at most 6 in t. Its Galois orbit
therefore supplies the irreducible six-dimensional summand
ℚ(ζ₉) of ℚ[C₉] beyond E(K₁) ⊗ ℚ. The lower bounds are 8 and 14.

## Exact vanishing and higher-layer nonvanishing

Write Y = 1 + T and use the generator 4 of the cyclotomic 3-group.
The Mazur–Tate element Θₙ(Y) of degree less than 3ⁿ is obtained by
summing real modular symbols in the trivial tame branch, so its
coefficient at Yʲ is the doubled symbol for 4ʲ/3^(n+1). The Fourier
intervals use the periods and unitary cusp transformation of
ArithmeticAndPadic234446.lean. The interval transform in the
accompanying program implements radix-three Fourier decomposition,
and agrees with the direct transform through Θ₄.

The exact polynomials Θ₀, Θ₁ and Θ₂ vanish. Modulo 3 the first
nonzero terms of Θ₃(1+T) and Θ₄(1+T) have degrees 14 and 32.
These degrees are smaller than the respective cyclotomic degrees
18 and 54. The Hecke relation at 3 gives
Θₙ₊₂ ≡ −Φ_(3^(n+1))(Y) Θₙ mod (3, Y^(3^(n+1)) − 1).
If the first degree of Θₙ modulo 3 is λₙ < 3ⁿ, the first degree of
Θₙ₊₂ is λₙ + 2·3ⁿ, which is less than 2·3^(n+1). Induction covers
all n ≥ 3. Each primitive character of level n evaluates Θₙ
nontrivially, since its cyclotomic polynomial reduces to the
monomial T^(2·3^(n−1)) modulo 3. Interpolation by the nonzero Gauss
sum proves exact central vanishing for the characters of conductor 9
and 27 and exact central nonvanishing at every higher conductor
in this tower. [Sprung, Section 2](https://arxiv.org/abs/1601.00010)

## The ordinary computation giving the upper bounds

At 5 let α be the unit root of X² − a₅X + 5, with α ≡ 1 (mod 5).
For a character χ of conductor m in {9, 27}, let Bχ(r) be the sum
of χ(b)⁻¹ [r+b/m]⁺ over units b mod m, using the periods of E.
The additive twist identity identifies Bχ with the normalized
plus symbols of the newform f⊗χ up to a nonzero scalar. The unit
root of the twist is u = αχ(5), and its nebentype at 5 is χ(5)².
Thus its ordinary measure on a + 5ᵏℤ₅ has weight
u^(−k) (Bχ(a/5ᵏ) − u⁻¹χ(5)² Bχ(a/5^(k−1))).
The program computes those sums with denominator m·5ᵏ for k ≤ 2.
Using powers of 6 for the cyclotomic variable, the degree-two
coefficient for m = 9 reduces to 3 + 3ζ, where ζ has order 3.
The degree-one coefficient for m = 27 reduces to
3 + 3ζ + 4ζ³ + 4ζ⁴, where ζ has order 9. These residues are in
the fields with defining polynomials Φ₃, Φ₉ modulo 5. Both
polynomials are irreducible since 5 has order 2 modulo 3 and
order 6 modulo 9. The reduction modulo Y⁵−1 preserves both degrees
in characteristic 5.

Kato's ordinary divisibility bounds the dimension of each
5-adic Selmer component by the corresponding order of vanishing.
The upper bounds are two per order-three character and one per
order-nine character. The lower bounds just proved exhaust them.
All higher-conductor components have rank zero and finite
5-primary Tate–Shafarevich groups by Kato's nonvanishing theorem.
The trivial character contributes rank four, with 5-primary
group trivial by the previous certificate. The Selmer corank
equals the Mordell–Weil rank at every finite layer, which gives
the rank and finiteness assertions above.
[Kato, Sections 14 and 17](https://archive.numdam.org/item/AST_2004__295__117_0.pdf)

## The base supersingular leading coefficient

Here a₃ = −3, and F = 3φ has characteristic polynomial X² + 3X + 3.
Use the basis (ω,Fω) of the de Rham module. Put Φᵢ = Φ_(3^i)(1+T),
Ωₙ = (1+T)^(3^n)−1, and Aᵢ = [[−3,Φᵢ],[−1,0]], A = Aᵢ(0).
With Hₙ = A₁⋯Aₙ and Wₙ = (Θₙ,ΦₙΘₙ₋₁), the exact integral pair
Zₙ = Wₙ Hₙ⁻¹ is computed by successively dividing the second
coordinate by Φₙ, …, Φ₁. At each step its value at primitive
3^i-th roots is zero by the Hecke relation and the identity
Aⱼ = A at those roots for j > i. Thus all divisions are integral.

For m ≥ n, Wₘ projects to Wₙ A^(m−n) modulo Ωₙ. Also Hₘ projects
to Hₙ A^(m−n), so ZₘHₙ−Wₙ belongs to Ωₙ ℤ₃[T]². In particular
Zₘ−Zₙ = T J adj(Hₙ) for an integral row J, since det Hₙ = Ωₙ/T.
This gives coefficientwise convergence to an integral pair Z.
In any fixed truncated degree, the factors adj(Aᵢ) reduce to
the same square-zero matrix modulo 3 for i sufficiently large.
For n = 7 the six factors with i ≥ 2 give three factors of 3
modulo T⁴ and hence determine Z modulo (27,T⁵).

Under the map B(x,y) = xω−yφω, right multiplication by A is
the action of φ⁻¹. The finite vector-valued L-polynomials are
Lₙ(T) = φ^(n+1) B(Wₙ). Equivalently they are obtained from
Zₙ Hₙ A^(−n−1) by applying B. The normalized matrix product
converges with constant term A⁻¹. This follows coefficientwise
from Φᵢ−3 = 3Ωᵢ₋₁ + Ωᵢ₋₁² and the denominator bound for powers
of φ. This is the supersingular modular-symbol distribution.
Kato's rank lower bound makes the limit vanish to order at
least 4, and the invertible constant matrix gives the same
vanishing for Z. Its degree-four coefficient is (0,18)
modulo 27. In the basis (ω,Fω) the transformation
(1−φ)⁻² φ B(x,y) is ((−9x+2y)/49,(2x+5y)/49).
Passing from T to the cyclotomic character parameter
T = 4^s−1 multiplies the degree-four coefficient by log₃(4)⁴.
Since log₃(4)/3 ≡ 1 mod 3, the corrected analytic leading term
is 3⁶(1,1) mod 3⁷ in the symbol convention above and is nonzero.
The choice of real period can change this vector by a 3-adic unit.

The four rational points are 3-saturated by the rank-four
reduction matrix in the companion program. The p-adic regulator
is 3⁶(1,1) mod 3⁷. PARI evaluates the Gram determinants in the
Néron basis at two precisions and changes to (ω,Fω); Lean checks
the determinant residues below. Both the rational torsion
order and the Tamagawa product are units at 3.
The Frobenius at 5 has nonsquare discriminant modulo 3.
At the multiplicative prime 117223 the discriminant has
valuation one, so tame inertia supplies the full transvection
subgroup parametrized by ℤ₃. Its conjugate with a different
residual fixed line supplies the opposite subgroup in an
integral basis. The two generate SL₂(ℤ₃), and the cyclotomic
determinant supplies GL₂(ℤ₃). Thus the integral form of Kato's
divisibility applies.

Perrin-Riou's leading term formula shows that the 3-primary
group is finite, since the algebraic and analytic orders
are both four. With the Euler correction (1−φ)⁻², comparison
to the regulator gives upper bound 6−6 = 0 for the valuation
of its order. In Perrin-Riou's notation the factor
(1−φ)⁻¹(1−φ⁻¹/3) is (7/3)(1−φ)⁻² and the local
L-factor on the other side is also 7/3. Equality of valuations
makes the integral divisibility quotient a power series with
unit constant coefficient. This gives the asserted
main-conjecture equality on this branch.
[Perrin-Riou, Theorems 3.1 and 4.3](https://doi.org/10.1080/10586458.2003.10504490)

An independent check at the first derivative for conductor
27 uses the same products. At a primitive ninth root ζ,
both Wₙ(ζ−1) and ZₘHₙ(ζ−1) vanish for m ≥ n ≥ 2.
The derivative discrepancy in the finite congruence is
3ⁿζ⁻¹ times an integral row. After removing the interpolation
factor φ³, its vector has both valuations at least
n−ceil((n−1)/2), since 3φ is integral and 3φ² = −I−3φ.
At n = 7 the second coordinate is nonzero modulo 81.
Thus the supersingular L-function also has a simple zero
at those six characters.

## The complex derivatives

The conductor-m twists have completed function with
Q = 234446 m² and root number χ(234446)τ(χ)²/m.
Writing z = log t, integrate
zʳ eᶻ fχ(i eᶻ/√Q) over the real line to obtain the r-th
completed derivative. On the positive half-line the Fricke
relation folds the negative samples into the conjugate twist,
with multiplier (−1)ʳ times the root number. The integrand
extends to |Im z| < π/2. On |Im z| ≤ 1, Hasse and substitution
t = eˣ bound its line integral by 16·4301²·4300³ for r = 1,2.
The mesh 1/16 trapezoid error is at most twice this bound
divided by 10^43−1. Beyond |x| = 13 the error is bounded by
the integral of 4·2107² t² exp(−t/2106) from t = 400000.
The exponential majorant decreases past the grid cutoff.
The interval program encloses the retained Fourier sums,
Gauss sums and grid weights.

The six primitive characters of conductor 27 have nonzero
first derivative and hence simple complex central zeros.
For conductor 9 the completed first derivative has modulus
less than 10⁻²³ and the completed second derivative is nonzero.
The exact vanishing of the conductor-9 first derivative and
of the original untwisted second derivative remain open here.
[Trefethen–Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf)

## Reproduction

Generate the Fourier JSON in PARI/GP with
print(ellan(ellinit([1,-1,0,-79,289]),10497600)).
Run supersingular_234446.py, ordinary_twists_234446.py and
twisted_complex_234446.py with that Fourier JSON path and an output
JSON path. Run gp -fq regulator_and_points_234446.gp for the exact
point, reduction and regulator checks. The Lean theorems below
verify the displayed polynomial identities and finite arithmetic.
-/

namespace LeftToSolve.BSD

private def curveEquation {R : Type*} [CommRing R] (x y : R) : R :=
  y^2+x*y-x^3+x^2+79*x-289

theorem cubicPoints234446 {R : Type*} [CommRing R] (u : R) (h : u^3-3*u+1=0) :
    curveEquation (-2+2*u+2*u^2) (21-10*u^2) = 0 ∧
    curveEquation (-1-2*u-2*u^2) (19+10*u-6*u^2) = 0 ∧
    curveEquation (2-2*u) (17-8*u-10*u^2) = 0 ∧
    curveEquation (1+2*u+3*u^2) (17-15*u-11*u^2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = (u^3-3*u+1)*(-8*u^3-24*u^2+60*u-36) := by unfold curveEquation; ring
      _ = 0 := by rw [h, zero_mul]
  · calc
      _ = (u^3-3*u+1)*(8*u^3+24*u^2+112*u-24) := by unfold curveEquation; ring
      _ = 0 := by rw [h, zero_mul]
  · calc
      _ = (u^3-3*u+1)*(100*u+188) := by unfold curveEquation; ring
      _ = 0 := by rw [h, zero_mul]
  · calc
      _ = (u^3-3*u+1)*(-27*u^3-54*u^2-47*u+96) := by unfold curveEquation; ring
      _ = 0 := by rw [h, zero_mul]

set_option maxHeartbeats 5000000 in
theorem ninthPoint234446 {R : Type*} [CommRing R] (t : R)
    (h : (t^3-3*t)^3-3*(t^3-3*t)+1=0) :
    curveEquation (t^8-t^7-10*t^6+6*t^5+30*t^4-9*t^3-22*t^2+3*t-5)
      (-8*t^8-7*t^7+61*t^6+47*t^5-145*t^4-89*t^3+113*t^2+42*t-17) = 0 := by
  calc
    _ = ((t^3-3*t)^3-3*(t^3-3*t)+1)*
        (-t^15+3*t^14+18*t^13-50*t^12-135*t^11+318*t^10+523*t^9-924*t^8
          -939*t^7+1216*t^6+267*t^5-807*t^4+822*t^3+536*t^2-267*t-160) := by
        unfold curveEquation
        ring
    _ = 0 := by rw [h, zero_mul]

private def baseRows : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  !![1,2,1,1; 1,0,2,2; 1,2,2,0; 0,0,1,1]

private def baseInverse : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  !![0,1,0,1; 2,1,0,2; 1,0,2,2; 2,0,1,2]

private def cubicRows : Matrix (Fin 8) (Fin 8) (ZMod 3) :=
  !![1,2,1,1,2,2,1,0; 1,2,1,1,2,0,2,2; 1,2,1,1,1,2,1,2; 1,2,0,1,0,2,2,2;
     1,0,1,0,0,1,1,0; 1,0,1,0,2,2,0,0; 1,0,1,0,0,2,0,0; 1,2,2,2,0,1,1,1]

private def cubicInverse : Matrix (Fin 8) (Fin 8) (ZMod 3) :=
  !![0,0,2,1,2,2,0,0; 0,2,1,1,1,2,1,1; 0,2,2,2,2,0,1,0; 1,0,0,1,2,2,2,1;
     0,0,0,0,0,2,1,0; 0,2,1,0,1,2,0,0; 0,2,1,0,2,2,2,0; 1,0,2,0,0,1,2,0]

set_option maxHeartbeats 6000000 in
theorem reductionMatrices234446 :
    baseRows * baseInverse = 1 ∧ cubicRows * cubicInverse = 1 := by
  decide +kernel

private def heightF : Matrix (Fin 4) (Fin 4) ℤ :=
  !![15,27,25,17; 27,66,65,25; 25,65,1,65; 17,25,65,67]

private def heightG : Matrix (Fin 4) (Fin 4) ℤ :=
  !![51,21,60,63; 21,42,39,45; 60,39,42,36; 63,45,36,54]

set_option maxHeartbeats 5000000 in
theorem regulator234446 :
    heightF.det % 81 = 36 ∧ (heightF + heightG).det % 81 = 9 ∧
    (36/9 : ℤ) % 3 = 1 ∧ ((9-36)/27*2 : ℤ) % 3 = 1 ∧
    ((-9*0 + 2*2)*49 : ℤ) % 3 = 1 ∧ ((2*0+5*2)*49 : ℤ) % 3 = 1 := by
  decide +kernel

private def theta3 : List ℤ :=
  [4,2,-2,-4,-2,2,2,-2,-4,-2,2,4,4,0,-2,0,2,0,-2,-4,-2,0,2,0,-2,0,4]

private def theta4 : List ℤ :=
  [-4,-4,10,8,0,-6,-6,0,8,10,-4,-4,-12,4,4,14,-6,2,-12,4,2,8,6,-4,0,-10,-2,
   -4,8,-4,4,-4,0,0,10,0,0,-10,-4,2,6,2,-10,-6,-10,16,4,16,-10,-6,-10,2,6,2,
   -4,-10,0,0,10,0,0,-4,4,-4,8,-4,-2,-10,0,-4,6,8,2,4,-12,2,-6,14,4,4,-12]

private def expandModThree (terms : List ℤ) (degree : ℕ) : List ℤ :=
  terms.foldr (fun value next ↦ ((value + next[0]?.getD 0) % 3) ::
    (List.range degree).map (fun j ↦ (next[j]?.getD 0 + next[j+1]?.getD 0) % 3))
    (List.replicate (degree+1) 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem higherLayerMoments234446 :
    expandModThree theta3 14 = List.replicate 14 0 ++ [2] ∧
    expandModThree theta4 32 = List.replicate 32 0 ++ [1] := by
  decide +kernel

private def masses9 : List (List ℤ) :=
  [[1,1,0], [1,2,4], [2,4,1], [4,2,1], [2,1,4]]

private def masses27 : List (List ℤ) :=
  [[2,2,4,2,2,2,0,3,2], [2,2,2,3,3,2,2,2,1], [3,0,2,2,2,4,2,2,2],
   [1,2,4,4,4,3,4,2,0], [2,4,3,4,4,4,2,1,0]]

private def twistJet (d : ℕ) (masses : List (List ℤ)) (k : ℕ) : List ℤ :=
  let coefficient (j : ℕ) := (List.range masses.length).foldl (fun acc i ↦
    let row := masses[i]?.getD []
    acc + (i.choose k : ℤ) * (row[j]?.getD 0)) 0
  (List.range (2*d)).map fun j ↦ (coefficient j - coefficient (j%d+2*d)) % 5

theorem ordinaryTwistMoments234446 :
    (List.range 3).map (twistJet 1 masses9) = [[0,0], [0,0], [3,3]] ∧
    (List.range 3).map (twistJet 3 masses27) =
      [[0,0,0,0,0,0], [3,3,0,4,4,0], [2,1,0,2,4,0]] := by
  decide +kernel

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.cubicPoints234446
#print axioms LeftToSolve.BSD.ninthPoint234446
#print axioms LeftToSolve.BSD.reductionMatrices234446
#print axioms LeftToSolve.BSD.regulator234446
#print axioms LeftToSolve.BSD.higherLayerMoments234446
#print axioms LeftToSolve.BSD.ordinaryTwistMoments234446
