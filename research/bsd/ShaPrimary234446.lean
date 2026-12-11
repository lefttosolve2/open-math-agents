-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Primary Tate–Shafarevich bounds and the complex second derivative of 234446.a1

Let `E = [1,-1,0,-79,289]` and `N = 234446`. The earlier descent and
winding-symbol certificates give arithmetic rank four and `L(E,1)=0`.
This file extends the arithmetic certificates to seven ordinary primes.
It also documents a directed enclosure for the untwisted complex second
derivative. [Earlier certificates](ArithmeticAndPadic234446.lean)

## The primary groups

For the 2-primary group, write the completed-square equation `Y²=h(X)`
and the cubic field `K=ℚ(b)` as in the earlier descent. The identification
of `H¹(ℚ,E[2])` with the norm-square kernel in `Kˣ/Kˣ²` follows from the
norm sequence for the étale cubic and the Kummer sequence. At each
finite prime `ℓ`, a Selmer class is represented in the local cubic
algebra by `X-b` for a point of `E(ℚℓ)`. In the case of infinity or a
2-torsion point, choose a representative away from these points in the
same local coset. Multiplication by 2 has nonzero differential over
`ℚℓ`, so the coset of `2 E(ℚℓ)` is open.

If `vℓ(X)<0`, the leading term in the monic cubic gives `3vℓ(X)=2vℓ(Y)`.
Each valuation of `X-b` is then even. If `X` is integral and `ℓ` is odd,
`ℤℓ[b]` is the full local order because the index is 16. Only the degree-one
prime corresponding to the factor `t-X` in the residue polynomial can
divide `X-b`. At 2 the two primes have distinct residues of `b`, namely
0 and 1, and residue degree one. In either case the square norm forces
even valuation. Thus all 2-Selmer classes land in the same norm-one
space of even-valuation squareclasses of dimension at most four. The
four rational point classes exhaust this dimension. The exact sequence
of 2-descent gives `Sha(E/ℚ)[2]=0`, and hence `Sha(E/ℚ)[2^∞]=0`. This
reproduces Cremona's calculation by an independent argument.
[Cremona, slide 28](https://people.maths.bris.ac.uk/~matyd/BSD2011/bsd2011-Cremona.pdf)

For the odd primes `p = 5, 7, 11, 13, 17, 19, 23`, the four points
`(6,-5)`, `(4,3)`, `(5,-2)` and `(8,-15)` generate a `p`-saturated
lattice. For each `p`, the four auxiliary reductions in `localData`
have point counts exactly divisible by `p`. Multiplication by
`#E(ℱ_q)/p` maps to the cyclic subgroup of order `p`. The four
coordinate characters form an invertible matrix over `ℱ_p`, so the
points span `E(ℚ)/pE(ℚ)` and their lattice index is prime to `p`.
The independent finite-field program verifies the auxiliary point counts.
Lean checks the affine projection arithmetic and the residue determinants.

A Frobenius element at the indicated good prime has nonsquare
characteristic polynomial discriminant modulo `p`, giving
irreducibility. At 117223 the reduction is multiplicative and the
minimal discriminant has valuation one. The Tate curve supplies a
nontrivial transvection in the mod-`p` image for each `p` here. An
irreducible subgroup with a transvection contains `SL₂(ℱ_p)` because
the transvection and a conjugate with distinct fixed lines generate
the two elementary unipotent subgroups. The cyclotomic determinant
then gives `GL₂(ℱ_p)`, and for `p≥5` the `p`-adic image is surjective.
[Stein–Wuthrich, Proposition 7.2 and Section 7](https://wstein.org/papers/shark/shark.pdf)

The finite ordinary cyclotomic calculations use the Néron period
normalization of `modular_symbols_234446.py`. With `γ=1+p`, if `c₄`
denotes the coefficient of `T⁴`, the residue table is

| prime | modulus | c₄ | vₚ(c₄) | vₚ(Regₚ) | vₚ(εₚ) |
| --- | --- | --- | --- | --- | --- |
| 5 | 5 | 2 | 0 | 2 | 2 |
| 7 | 49 | 42 | 1 | 5 | 0 |
| 11 | 11 | 4 | 0 | 4 | 0 |
| 13 | 13 | 9 | 0 | 4 | 0 |
| 17 | 17 | 8 | 0 | 4 | 0 |
| 19 | 19 | 2 | 0 | 4 | 0 |
| 23 | 23 | 1 | 0 | 4 | 0 |

The analytic order is at most four by these residues and at least
four by Kato. The algebraic characteristic series therefore also has
order four, by its rank lower bound and integral Kato divisibility.
For a good ordinary unit root `u`, `εₚ=(1-u⁻¹)²` has valuation
`2 vₚ(#E(ℱ_p))`, since `#E(ℱ_p)=(1-u)(1-p/u)`. PARI computes the
cyclotomic regulator to two precisions and separately reconstructs it
as the determinant of the canonical height matrix. The integral
matrix in the certificate is this Gram matrix divided by `p^scaling`.
Lean checks the determinants modulo the stated precisions, the
cyclotomic coefficients and the resulting bound. The normalized
regulator has valuation `vₚ(Regₚ)-4`, since `vₚ(logₚ(1+p))=1`.
[Kato's integral divisibility and the regulator formula](https://wstein.org/papers/shark/shark.pdf)
[PARI's canonical cyclotomic regulator](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html#ellpadicregulator)

Both the rational torsion and the product of Tamagawa numbers are
prime to these odd primes. Schneider–Perrin-Riou and Kato give the
upper bound `vₚ(c₄)-vₚ(εₚ)-(vₚ(Regₚ)-4)` for the valuation of the
order of the finite primary group. It is zero in all seven cases.
Moreover, at 5, 11, 13, 17, 19 and 23 the quotient by `T⁴` has a
unit constant term. Its values at all nontrivial finite cyclotomic
characters are nonzero. At 7 the earlier proof uses the unit
coefficient of degree six. Interpolation and Kato give rank four
throughout each of these seven cyclotomic towers. [Kato, Section 14](https://www.numdam.org/article/AST_2004__295__117_0.pdf)

## A rigorous bound for `L''(E,1)`

Write `a = 2π/√N`, and let `f` be the normalized weight-two newform.
The function `G(z) = z² e^z f(i e^z / √N)` is analytic for
`|Im z| < π/2`. The Fricke eigenvalue is `-1`, so `G(-z)=G(z)`.
Its real-line integral is `Λ''(1)`. The exact winding zero and
reflection give `L(E,1)=L'(E,1)=0`, and therefore
`L''(E,1)=a ∫_ℝ G(x) dx` in the usual completion normalization.

On each line `z=x+iy`, `|y|≤1`, symmetry reduces the bound to `x≥0`.
Set `t=e^x`. The real part of the Fourier exponent has decay at least
`t/160`, since `a>1/78` and `cos y≥1/2`. By `|a_n|≤2n`, the absolute
Fourier series is bounded by `2*161²*exp(-t/160)` for `t≥1`.
Also `|z|²≤1+x²≤2t²`. Substitution `dt=t dx` gives line mass at most
`M=16*161²*160³` and uniform decay on the strip. Theorem 5.1 of
Trefethen–Weideman bounds the step-`1/80` trapezoid error by
`2M/(exp(160π)-1) < 2M/(10^218-1)`.
[Trefethen–Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf)

For the terms beyond `|x|=11`, the majorant
`2*79²*x²*exp(x-e^x/78)` is decreasing for `x≥11`.
The step-weighted discrete tail is at most its two-sided integral.
With `e^11>50000` and `x²≤e^(2x)`, this is less than
`4*79²*(78*50000²+2*78²*50000+2*78³)/10^270 < 10^-250`.
The accompanying program bounds the retained sums with directed
integer arithmetic, a geometric Hasse bound for the omitted Fourier
coefficients, and the analytic error terms above. It gives
`|L''(E,1)| < 5*10^-208`.

### A zero-counting consequence

Let `z=s-1` and write the even expansion `Λ(1+z)=a₂ z² + a₄ z⁴ + …`.
The bound above gives `|a₂| < 39*5*10^-208`, since `a>1/78`.
The earlier fourth-moment certificate gives `a₄>1300/24`.
On `|z|=1`, the two Mellin integrals over `t>1` give
`|Λ(1+z)| ≤ 4*79² ∫₁^∞ t exp(-t/78) dt ≤ 4*79²*78²`.
Cauchy's estimate bounds every Taylor coefficient by this last constant
`B`. For `r=10^-103` the exact comparison is
`39*5*10^-208 + B*r⁴/(1-r²) < (1300/24)*r²`.
By Rouché the function `Λ(1+z)/z²` has two zeros in the disk `|z|<r`,
counting multiplicity. The completion factor is holomorphic and
nonzero there, so `L(E,s)` has exactly four zeros in that disk.

If `L''(E,1)` is nonzero, the order at the center is two and the
other two zeros are a simple symmetric pair. By reality, parity and
the signs of `Λ(1+z)/z²` at `r` and `ir`, the pair is real for negative
`L''(E,1)` and purely imaginary relative to the center for positive
`L''(E,1)`. If the derivative vanishes, the center has order four.
The exact vanishing remains open. [Fourth moment certificate](FourthMoment234446.lean)

## Reproduction

Generate the coefficients with PARI/GP using the command
`print(ellan(ellinit([1,-1,0,-79,289]),846400))`, saved as JSON.
All four numerical programs use exact integer, rational or p-adic
arithmetic for their certificates.

```sh
python3 local_certificates_234446.py /tmp/local-234446.json
python3 ordinary_windows_234446.py /tmp/fourier-234446.json /tmp/windows-234446.json
gp -fq regulators_234446.gp
python3 complex_second_234446.py /tmp/fourier-234446.json /tmp/second-234446.json
```
-/

open Finset Matrix

namespace LeftToSolve.BSD

private def modPow (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel+1, e, b, acc =>
    if e = 0 then acc else
      modPow m fuel (e/2) ((b*b) % m) (if e % 2 = 0 then acc else (acc*b) % m)

private def count (q : ℕ) : ℕ :=
  let e := (q-1)/2
  1 + (List.range q).foldl (fun total n ↦
    let x : ℤ := n
    let d := ((4*x^3-3*x^2-316*x+1156) % (q : ℤ)).toNat
    total + (if d = 0 then 1 else if modPow q (e+1) e d 1 = 1 then 2 else 0)) 0

private abbrev AffineResidue := Option (ℤ × ℤ)

private def affineAdd (q : ℕ) : AffineResidue → AffineResidue → AffineResidue
  | none, Q => Q
  | P, none => P
  | some (x,y), some (z,w) =>
    let m : ℤ := q
    if x = z ∧ (y+w+x) % m = 0 then none else
      let num := if x = z then 3*x^2-2*x-79-y else w-y
      let den := if x = z then 2*y+x else z-x
      let denInv := modPow q q (q-2) (den%m).toNat 1
      let slope := num * (denInv : ℤ) % m
      let x₃ := (slope^2+slope+1-x-z) % m
      let y₃ := (-(slope+1)*x₃-y+slope*x) % m
      some (x₃,y₃)

private def affineMul (q : ℕ) : ℕ → ℕ → AffineResidue → AffineResidue → AffineResidue
  | 0, _, _, acc => acc
  | fuel+1, e, A, acc => if e = 0 then acc else
      affineMul q fuel (e/2) (affineAdd q A A) (if e%2=0 then acc else affineAdd q acc A)

private def generators : List (ℤ × ℤ) := [(6, -5), (4, 3), (5, -2), (8, -15)]

private structure ReductionRow where
  prime : ℕ
  pointCount : ℕ
  generatorIndex : ℕ
  coordinates : List ℕ

private def reductionCheck (p : ℕ) (row : ReductionRow) : Bool :=
  let q := row.prime
  let scale := row.pointCount / p
  let pts := generators.map (fun (x,y) ↦ (some (x%(q : ℤ),y%(q : ℤ)) : AffineResidue))
  let images := pts.map (fun P ↦ affineMul q (scale+1) scale P none)
  let G := (images[row.generatorIndex]?).getD none
  decide (Nat.Prime q ∧ q ≠ p ∧ q ≠ 2 ∧ 234446 % q ≠ 0 ∧ row.pointCount % p = 0 ∧
    row.pointCount % p^2 ≠ 0 ∧ G ≠ none ∧ affineMul q (p+1) p G none = none ∧
    images = row.coordinates.map (fun j ↦ affineMul q (j+1) j G none))

private structure LocalData where
  p : ℕ
  aP : ℤ
  qFrob : ℕ
  aFrob : ℤ
  rows : List ReductionRow
  minor : ℤ

private def localData : List LocalData :=
  [⟨5, -4, 3, -3,
      [⟨13, 20, 0, [1, 2, 3, 4]⟩,
       ⟨23, 30, 0, [1, 1, 4, 2]⟩,
       ⟨59, 60, 0, [1, 1, 0, 1]⟩,
       ⟨71, 85, 0, [1, 2, 2, 3]⟩], 2⟩,
   ⟨7, -5, 5, -4,
      [⟨3, 7, 0, [1, 5, 3, 4]⟩,
       ⟨19, 28, 0, [1, 0, 1, 4]⟩,
       ⟨47, 56, 1, [0, 1, 1, 5]⟩,
       ⟨79, 70, 1, [0, 1, 3, 6]⟩], 5⟩,
   ⟨11, -6, 3, -3,
      [⟨127, 143, 0, [1, 10, 7, 5]⟩,
       ⟨167, 154, 0, [1, 1, 8, 8]⟩,
       ⟨199, 220, 0, [1, 5, 3, 0]⟩,
       ⟨241, 231, 0, [1, 2, 5, 3]⟩], 4⟩,
   ⟨13, -6, 11, -6,
      [⟨7, 13, 0, [1, 9, 2, 7]⟩,
       ⟨97, 91, 0, [1, 12, 5, 1]⟩,
       ⟨127, 143, 0, [1, 7, 4, 3]⟩,
       ⟨181, 208, 0, [1, 12, 11, 4]⟩], 11⟩,
   ⟨17, -6, 3, -3,
      [⟨41, 51, 0, [1, 7, 12, 2]⟩,
       ⟨71, 85, 0, [1, 12, 14, 11]⟩,
       ⟨101, 102, 0, [1, 16, 11, 12]⟩,
       ⟨151, 136, 0, [1, 5, 10, 9]⟩], 8⟩,
   ⟨19, -8, 5, -4,
      [⟨149, 152, 0, [1, 16, 3, 11]⟩,
       ⟨449, 456, 0, [1, 10, 14, 10]⟩,
       ⟨631, 646, 1, [0, 1, 18, 9]⟩,
       ⟨829, 779, 0, [1, 14, 14, 8]⟩], 3⟩,
   ⟨23, -6, 3, -3,
      [⟨61, 69, 0, [1, 0, 9, 3]⟩,
       ⟨163, 184, 1, [0, 1, 20, 14]⟩,
       ⟨419, 414, 0, [1, 14, 4, 18]⟩,
       ⟨773, 782, 0, [1, 17, 14, 22]⟩], 9⟩]

private def matrixOf (data : List (List ℤ)) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j ↦ ((data[i.val]?.getD [])[j.val]?).getD 0

private def detThree (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
    - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
    + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

private def detFour (A : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  ∑ j : Fin 4, (-1) ^ j.val * A 0 j * detThree (A.submatrix Fin.succ j.succAbove)

private theorem detFour_eq (A : Matrix (Fin 4) (Fin 4) ℤ) : detFour A = A.det := by
  rw [Matrix.det_succ_row_zero, detFour]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_fin_three]
  rfl

private def localCheck (entry : LocalData) : Bool :=
  let p := entry.p
  let q := entry.qFrob
  let A := matrixOf (entry.rows.map (fun row ↦ row.coordinates.map Int.ofNat))
  let d : ZMod p := entry.aFrob^2-4*(q : ℤ)
  decide (Nat.Prime p ∧ Nat.Prime q ∧ q ≠ p ∧ 234446 % q ≠ 0 ∧ 234446 % p ≠ 0 ∧
    entry.aP = (p : ℤ)+1-(count p : ℤ) ∧ entry.aP % (p : ℤ) ≠ 0 ∧
    entry.aFrob = (q : ℤ)+1-(count q : ℤ) ∧ d^((p-1)/2) = -1 ∧
    entry.rows.length = 4 ∧ detFour A % (p : ℤ) = entry.minor ∧ entry.minor % (p : ℤ) ≠ 0) &&
    entry.rows.all (reductionCheck p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- At the certified auxiliary point counts, the reduction characters,
determinants, and nonsquare Frobenius discriminants check for all seven primes. -/
theorem checked234446_local_certificates : localData.all localCheck = true := by
  decide +kernel

private structure ArithmeticData where
  p : ℕ
  card : ℕ
  scaling : ℤ
  integralDetVal : ℕ
  matrix : List (List ℤ)
  leadingVal : ℕ
  eulerVal : ℕ
  modulus : ℕ
  masses : List ℤ
  coefficients : List ℤ

private def arithmeticData : List ArithmeticData :=
  [⟨5, 10, -1, 6,
      [[51532, 49380, 60091, 44467], [49380, 25950, 46565, 11230], [60091, 46565, 64483, 40721], [44467, 11230, 40721, 20752]],
      0, 1, 5, [2, 2, 2, 2, 2], [0, 0, 0, 0, 2]⟩,
   ⟨7, 13, 1, 1,
      [[46, 38, 25, 39], [38, 5, 18, 42], [25, 18, 47, 22], [39, 42, 22, 46]],
      1, 0, 49, [0, 24, 40, 44, 48, 31, 24, 24, 39, 35, 10, 9, 1, 44, 48, 0, 45, 29, 29, 45, 0, 48, 44, 1, 9, 10, 35, 39, 24, 24, 31, 48, 44, 40, 24, 0, 4, 31, 9, 34, 21, 48, 39, 48, 21, 34, 9, 31, 4], [0, 0, 0, 0, 42, 14, 29]⟩,
   ⟨11, 18, 1, 0,
      [[9, 5, 2, 10], [5, 9, 2, 2], [2, 2, 5, 0], [10, 2, 0, 5]],
      0, 0, 11, [8, 3, 0, 3, 3, 3, 3, 0, 3, 8, 10], [0, 0, 0, 0, 4]⟩,
   ⟨13, 20, 1, 0,
      [[2, 0, 1, 12], [0, 5, 7, 5], [1, 7, 5, 10], [12, 5, 10, 1]],
      0, 0, 13, [11, 9, 11, 10, 4, 12, 3, 1, 1, 3, 12, 4, 10], [0, 0, 0, 0, 9]⟩,
   ⟨17, 24, 1, 0,
      [[6, 15, 15, 13], [15, 8, 5, 2], [15, 5, 1, 9], [13, 2, 9, 13]],
      0, 0, 17, [16, 10, 8, 10, 16, 16, 7, 10, 13, 4, 5, 5, 4, 13, 10, 7, 16], [0, 0, 0, 0, 8]⟩,
   ⟨19, 28, 1, 0,
      [[10, 18, 14, 6], [18, 18, 13, 4], [14, 13, 11, 5], [6, 4, 5, 4]],
      0, 0, 19, [2, 17, 8, 1, 3, 10, 10, 0, 11, 9, 11, 0, 10, 10, 3, 1, 8, 17, 2], [0, 0, 0, 0, 2]⟩,
   ⟨23, 30, 1, 0,
      [[8, 19, 17, 22], [19, 4, 12, 18], [17, 12, 10, 7], [22, 18, 7, 22]],
      0, 0, 23, [10, 13, 8, 17, 11, 17, 4, 14, 11, 10, 11, 14, 4, 17, 11, 17, 8, 13, 10, 16, 12, 12, 16], [0, 0, 0, 0, 1]⟩]

private def valuationTest (p : ℕ) (v : ℕ) (x : ℤ) : Prop :=
  x % (p : ℤ)^v = 0 ∧ x % (p : ℤ)^(v+1) ≠ 0

local instance (p v : ℕ) (x : ℤ) : Decidable (valuationTest p v x) := by
  unfold valuationTest
  infer_instance

private def arithmeticCheck (row : ArithmeticData) : Bool :=
  let m := row.masses.length
  let calculate (j : ℕ) := ((List.range m).foldl (fun r i ↦
    r + (row.masses[i]?.getD 0) * (i.choose j : ℤ)) 0) % (row.modulus : ℤ)
  let det := detFour (matrixOf row.matrix)
  let regVal := (row.integralDetVal : ℤ) + 4*row.scaling
  decide (row.modulus = row.p ^ (row.leadingVal + 1) ∧
    (List.range row.coefficients.length).map calculate = row.coefficients ∧
    row.coefficients.take 4 = [0, 0, 0, 0] ∧ valuationTest row.p row.leadingVal (calculate 4) ∧
    (List.range (row.coefficients.length-1)).all
      (fun j ↦ (m.choose (j+1)) % row.modulus == 0) = true ∧
    valuationTest row.p row.integralDetVal det ∧ valuationTest row.p row.eulerVal row.card ∧
    (row.leadingVal : ℤ) - 2*(row.eulerVal : ℤ) - (regVal-4) = 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
/-- The leading coefficient, Euler multiplier and saturated regulator residues
produce the bound zero for each valuation of the primary order. -/
theorem checked234446_primary_bounds : arithmeticData.all arithmeticCheck = true := by
  decide +kernel


end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.checked234446_local_certificates

#print axioms LeftToSolve.BSD.checked234446_primary_bounds
