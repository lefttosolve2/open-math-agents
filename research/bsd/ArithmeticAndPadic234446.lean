-- SPDX-License-Identifier: Apache-2.0
import FourthMoment234446
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Descent, winding symbol and cyclotomic coefficients of 234446.a1

## Mordell–Weil rank

For `Y = 8y + 4x` and `X = 4x` the curve is `Y² = h(X)`, where
`h(X) = X³ - 3X² - 1264X + 18496`. Let `a` solve
`g(a) = a³ - a² - 64a + 170 = 0`, and put `b = 46 - 6a - a²`.
The identity checked below gives `h(b) = 0`. The polynomial `g` has
no root modulo 3, so the field `K = ℚ(a) = ℚ(b)` is cubic.
The discriminant of `g` is `468892 = 4 · 117223`. The index of `ℤ[a]`
in the maximal order is 1. The only other possible index is 2, which
would make the field discriminant `117223 ≡ 3 (mod 4)`.
The discriminant of `h` is 256 times that of `g`, so `ℤ[b]` has index 16.

The usual 2-descent map sends `P = (X,Y)` to the squareclass of `X-b`.
It embeds `E(ℚ)/2E(ℚ)` into norm-one squareclasses. The valuations of
`X-b` are even at all finite primes. If `vₚ(X) < 0`, the monic cubic
makes `vₚ(X)` even. Otherwise, at odd `p` only the prime ideal given by
the linear factor `t-X` of `h` modulo `p` can divide `X-b`, and it has
residue degree one. This uses the index 16, including at 117223. At 2
there are two primes given by `t²(t-1)` in `g` modulo 2, and `b` has
residues 0 and 1. Again at most one prime of residue degree one can
divide `X-b`. The identity `Norm(X-b) = Y²` now forces even valuations.
[2-descent over the cubic algebra](https://archive.mpim-bonn.mpg.de/id/eprint/3001/1/preprint_2016_32.pdf)

Since `K` is totally real, the Minkowski bound is
`(2/9) sqrt(468892) < 153`. The companion descent program enumerates the
46 prime ideals of norm at most 152 and produces 44 principal-ideal
relations. Each relation from a nonrational integer uses its exact norm
and has only one prime ideal divisor above each rational prime in its
norm. The independence check below gives `dim Cl(K)[2] ≤ 2`. The group
of squareclasses of even valuation maps onto `Cl(K)[2]` with kernel
`O_K^×/(O_K^×)²`, of dimension three. Its norm takes values in `{±1}`
and sends `-1` to `-1`, giving a norm-one dimension at most four.
The four explicit points in the table have independent squareclasses by
quadratic residue characters at 5, 11, 13 and 17. Thus the arithmetic
rank is exactly four. The integer program produces the principal
relations, and Lean checks the invertible minor and point characters.

## Exact central value and two cyclotomic L-functions

The curve is semistable with conductor `2 · 117223`. Its rational isogeny
class has one curve, so it is optimal. The real period is about
`1.4863359236`, with two real components. Counts 10 and 13 at 5 and 7
imply trivial rational torsion. The semistable Manin constant theorem
and the unitary cusp denominator bound therefore apply to the real
modular symbols. The program checks the doubled normalized symbols,
which lie in `ℤ`. [Isogeny class](https://www.lmfdb.org/EllipticCurve/Q/234446/a/1)
[Česnavičius](https://arxiv.org/abs/1703.02951)
[Wuthrich, Proposition 1](https://arxiv.org/abs/1608.06423)

For a cusp `r = a/m` with `gcd(m,N) = 1`, split the integral at height
`1/(m√N)`. The Fricke transform sends the remaining segment to one
starting at the same height over `(-aN)⁻¹/m`. The Fricke eigenvalue
is `-1`, so the two Fourier integrals are added. The program uses
directed integer rounding for the finite sums, the geometric Hasse
majorant for their tails, and the arithmetic-geometric mean for the
real period. It isolates 463 symbols as integers in the doubled
normalization. In particular, the winding symbol `[0]^+` is exactly
zero. The last Lean theorem uses the resulting holomorphic central
zero in the earlier quartic certificate.
[Wuthrich, equations (8) and (9)](https://www.maths.nottingham.ac.uk/plp/pmzcw/download/modsym.pdf)

For `p = 7, 11`, put `u` for the unit root of `x²-aₚx+p` and use
`γ = 1+p` for the cyclotomic generator. The normalized ordinary measure
on `a+p^kℤₚ` has mass `u^(-k)([a/p^k]^+ - u^(-1)[a/p^(k-1)]^+)`.
Write its trivial Teichmüller branch as `Fₚ(T)` with `γ = 1+T`.
At `p=7`, projecting to the group of order 49 gives degrees 0 through
6 modulo 49 as `[0,0,0,0,42,14,29]`. At `p=11`, the group of order 11
gives degrees 0 through 4 modulo 11 as `[0,0,0,0,4]`. Lean checks
these finite calculations from the isolated symbol data and verifies
the stated truncations of the group relations.
[Pollack–Weston, Section 3.2](https://math.bu.edu/people/rpollack/Papers/Mazur-Tate_elements_of_modular_forms.pdf)

The nonzero fourth residues give upper bounds of four on the two
orders. Kato's Theorem 18.4 and arithmetic rank four give lower bounds
of four and show that both primary Tate–Shafarevich groups are finite.
The Iwasawa pairs `(μ, λ)` are `(0,6)` at 7 and `(0,4)` at 11.
[Kato, Section 18](https://www.numdam.org/article/AST_2004__295__117_0.pdf)

There is also a consequence for complex twisted values. For a
nontrivial finite-order character in either cyclotomic `ℤₚ`-extension,
put `T = ζ_(p^r) - 1`. In `F₁₁(T)/T⁴` the constant term is a unit,
so the value is nonzero. In `F₇(T)/T⁴` the quadratic term has valuation
`2 v₇(T) ≤ 1/3`, the constant and linear terms have valuation at least
1, and every higher term has greater valuation than the quadratic term.
Thus both evaluations are nonzero, and ordinary interpolation gives
nonzero complex `L(E,χ,1)` for every such nontrivial character. By
Kato's Corollary 14.3 all nontrivial character components of the
Mordell–Weil group have rank zero at every finite layer in either
tower, so the rank stays four throughout both towers. The untwisted
complex equality `L''(E,1) = 0` remains open.
[Kato, Section 14](https://www.numdam.org/article/AST_2004__295__117_0.pdf)

## Reproduction

Generate the Fourier input using PARI/GP.

```gp
print(ellan(ellinit([1,-1,0,-79,289]),548800))
```

Save that array as JSON, then run the two companion programs.

```sh
python3 descent_234446.py /tmp/descent-234446.json
python3 modular_symbols_234446.py /tmp/fourier-234446.json /tmp/symbols-234446.json
```
-/

open Finset Matrix Polynomial

namespace LeftToSolve.BSD

/-- The integral equation used for 2-descent follows by completing the square. -/
theorem descent234446_equation {x y : ℚ}
    (h : y ^ 2 + x * y = x ^ 3 - x ^ 2 - 79 * x + 289) :
    (8*y + 4*x)^2 = (4*x)^3 - 3*(4*x)^2 - 1264*(4*x) + 18496 := by
  nlinarith only [h]

private def cubic (x : ℤ) : ℤ := x^3 - x^2 - 64*x + 170
private def torsionCubic (x : ℤ) : ℤ := x^3 - 3*x^2 - 1264*x + 18496

private theorem cubic_mod_three_no_root : ∀ a : Fin 3, cubic a.val % 3 ≠ 0 := by
  decide +kernel

private theorem cubic_field_identity (a : ℤ) :
    torsionCubic (46-6*a-a^2) = cubic a * (-a^3-19*a^2-56*a+302) := by
  unfold torsionCubic cubic
  ring

set_option maxRecDepth 100000 in
private theorem field_discriminant_data :
    (468892 : ℕ) = 4 * 117223 ∧ Nat.Prime 117223 ∧
      9^2 * 152^2 ≤ 4 * 468892 ∧ 4 * 468892 < 9^2 * 153^2 := by
  norm_num

private def relationRows : Array ℕ :=
  #[2, 4, 24, 96, 1792,
    57344, 3670016, 29360128, 939524096, 30064771072,
    481036337152, 3848290697216, 61572651155456, 265, 16844800,
    524290, 557056, 4360, 424, 38654705792,
    139586438144, 68719477762, 549756076545, 17592186044929, 17179869184,
    8589935617, 8389120, 268976128, 134219904, 1073742849,
    1196033, 1099511627792, 2049, 4398048608273, 2114560,
    65568, 2199024304128, 274877915152, 4194368, 8796629893120,
    35201554055170, 8591048706, 100663296, 67108992]

private def pivotColumns : Array ℕ :=
  #[1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
    35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]

private def inverseRows : Array ℕ :=
  #[1, 2, 4, 1671170396432, 1671170396440,
    1671170142480, 8192, 313599737992, 313599746200, 4294967296,
    139264, 3887407141233, 3887407042896, 98305, 1705530134800,
    331853390041, 3975458109701, 32769, 4140877279625, 4140877246920,
    1946048303384, 313532629128, 1701235183888, 14865309675792, 10467263164688,
    1666606739728, 3887272857937, 2255294308673, 314136617112, 4024849241460,
    313650078360, 313633300632, 16777216, 1976197239688, 313601843353,
    4261138527724, 4024846094709, 4211744242061, 2147483652, 4209596756361,
    4149467181516, 2805050122561, 313608126600, 3041348841929]

private def relationMatrix : Matrix (Fin 44) (Fin 46) (ZMod 2) :=
  fun i j ↦ ((relationRows[i.val]?.getD 0).testBit j.val).toNat

private def selectedColumn (j : Fin 44) : Fin 46 :=
  ⟨(pivotColumns[j.val]?.getD 0) % 46, Nat.mod_lt _ (by decide)⟩

private def pivotMatrix : Matrix (Fin 44) (Fin 44) (ZMod 2) :=
  fun i j ↦ relationMatrix i (selectedColumn j)

private def inverseMatrix : Matrix (Fin 44) (Fin 44) (ZMod 2) :=
  fun i j ↦ ((inverseRows[i.val]?.getD 0).testBit j.val).toNat

local instance (i j : Fin 44) : Decidable ((pivotMatrix * inverseMatrix) i j =
    (1 : Matrix (Fin 44) (Fin 44) (ZMod 2)) i j) := ZMod.decidableEq 2 _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pivot_mul_inverse : pivotMatrix * inverseMatrix = 1 := by
  ext i j
  revert i j
  decide +kernel

/-- The finite principal-ideal table has 44 linearly independent rows. -/
theorem descent234446_relation_rows_independent :
    LinearIndependent (ZMod 2) (fun i ↦ relationMatrix i) := by
  apply LinearIndependent.of_comp (LinearMap.funLeft (ZMod 2) (ZMod 2) selectedColumn)
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A := pivotMatrix)
  have h := congrArg Matrix.det pivot_mul_inverse
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

private def pointX : Array ℤ := #[-10, -9, -8, 0]
private def pointY : Array ℤ := #[7, 19, 23, 17]
private def residuePrime : Array ℕ := #[5, 11, 13, 17]
private def residueRoot : Array ℤ := #[0, 9, 11, 6]

private def character (k j : ℕ) : ℕ :=
  let p := residuePrime[k]?.getD 2
  let a := residueRoot[k]?.getD 0
  let x := pointX[j]?.getD 0
  let r := (4*x + a^2 + 6*a - 46) % (p : ℤ)
  if r ^ ((p-1)/2) % (p : ℤ) = 1 then 0 else 1

private theorem character_data_valid :
    (∀ j : Fin 4, let x := pointX[j.val]?.getD 0; let y := pointY[j.val]?.getD 0
      y^2 + x*y = x^3 - x^2 - 79*x + 289) ∧
    (∀ k : Fin 4, Nat.Prime (residuePrime[k.val]?.getD 2) ∧
      cubic (residueRoot[k.val]?.getD 0) % (residuePrime[k.val]?.getD 2 : ℤ) = 0) ∧
    (∀ k j : Fin 4, let a := residueRoot[k.val]?.getD 0; let x := pointX[j.val]?.getD 0
      (4*x + a^2 + 6*a - 46) % (residuePrime[k.val]?.getD 2 : ℤ) ≠ 0) := by
  decide +kernel

/-- Every nonempty product of point classes has a nonsquare reduction at one
of the four residue characters. -/
theorem descent234446_characters_detect_products :
    ∀ mask : Fin 16, mask.val ≠ 0 → ∃ k : Fin 4,
      ((List.range 4).foldl (fun sum j ↦ sum + (mask.val.testBit j).toNat * character k.val j) 0) % 2 = 1 := by
  decide +kernel

private def symbols11Twice : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def symbols49Twice : Array ℤ :=
  #[0, 2, -4, 4, 0, 0, 4, 0, 0, -4, 0, -2, 4, -4, 0, -2,
    0, 0, 2, 0, 0, 0, 0, 4, -4, -4, 4, 0, 0, 0, 0, 2,
    0, 0, -2, 0, -4, 4, -2, 0, -4, 0, 0, 4, 0, 0, 4, -4,
    2]

private def symbols121Twice : Array ℤ :=
  #[0, 2, 0, -8, -4, -2, 0, 2, -2, 6, 0, 0, 0, -2, 2, 2,
    -2, -2, 4, 0, -4, 6, 0, -4, 4, 6, -4, -4, 8, -6, 8, -8,
    -4, 0, 4, 4, -2, 0, -8, 6, 6, 0, -4, 0, 0, 0, -2, -2,
    0, 2, 0, 0, 2, 6, -6, 0, 2, 0, -4, 0, 2, 2, 0, -4,
    0, 2, 0, -6, 6, 2, 0, 0, 2, 0, -2, -2, 0, 0, 0, -4,
    0, 6, 6, -8, 0, -2, 4, 4, 0, -4, -8, 8, -6, 8, -4, -4,
    6, 4, -4, 0, 6, -4, 0, 4, -2, -2, 2, 2, -2, 0, 0, 0,
    6, -2, 2, 0, -2, -4, -8, 0, 2]

private def symbols343Twice : Array ℤ :=
  #[0, -2, 8, -2, -8, -6, -8, 0, 12, 0, -6, -4, 8, -6, 0, 2,
    -10, -4, 2, -12, 12, 0, -4, -2, -6, 8, 8, -2, 0, 8, 12, -2,
    -2, 0, -4, 0, -8, 0, 14, 12, -8, 16, 0, 20, 14, 4, -8, 2,
    0, 0, 6, 16, -8, 12, -2, -4, 0, -4, -10, -4, -14, -2, 8, 0,
    14, 4, 10, -6, 4, 6, 0, 0, 6, 10, 10, 0, -2, 0, -8, 12,
    10, 4, -2, -2, 0, 10, -18, 4, -8, 12, -8, 0, 2, 0, 6, 20,
    12, 2, 0, 10, -10, 2, -4, 0, -2, 0, -6, 16, 16, 10, 6, 8,
    0, 10, 0, -6, 6, -8, -4, 0, 10, -12, -2, -8, -18, -6, 0, -18,
    -12, -20, 0, -6, -14, 0, 10, -2, -2, -6, 2, -4, 0, -8, 4, 8,
    -4, -8, -20, 0, -6, 0, -20, -18, -10, -20, 0, -6, 8, -4, 2, -12,
    -2, 0, 4, 14, -2, 0, 4, 4, 0, 4, -2, 8, 8, -2, 4, 0,
    4, 4, 0, -2, 14, 4, 0, -2, -12, 2, -4, 8, -6, 0, -20, -10,
    -18, -20, 0, -6, 0, -20, -8, -4, 8, 4, -8, 0, -4, 2, -6, -2,
    -2, 10, 0, -14, -6, 0, -20, -12, -18, 0, -6, -18, -8, -2, -12, 10,
    0, -4, -8, 6, -6, 0, 10, 0, 8, 6, 10, 16, 16, -6, 0, -2,
    0, -4, 2, -10, 10, 0, 2, 12, 20, 6, 0, 2, 0, -8, 12, -8,
    4, -18, 10, 0, -2, -2, 4, 10, 12, -8, 0, -2, 0, 10, 10, 6,
    0, 0, 6, 4, -6, 10, 4, 14, 0, 8, -2, -14, -4, -10, -4, 0,
    -4, -2, 12, -8, 16, 6, 0, 0, 2, -8, 4, 14, 20, 0, 16, -8,
    12, 14, 0, -8, 0, -4, 0, -2, -2, 12, 8, 0, -2, 8, 8, -6,
    -2, -4, 0, 12, -12, 2, -4, -10, 2, 0, -6, 8, -4, -6, 0, 12,
    0, -8, -6, -8, -2, 8, -2]

private def projectionPowers (base modulus : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, r => r :: projectionPowers base modulus n ((r * base) % modulus)

private def moment (p level degree : ℕ) (modulus invRoot invTwo : ℤ)
    (symbols symbolsPrevious : Array ℤ) : ℤ :=
  let m := p ^ level
  let previous := p ^ (level - 1)
  let exponents := projectionPowers (((p+1) ^ (p-1)) % m) m previous 1
  ((List.range m).foldl (fun total a ↦
    if a % p = 0 then total else
    let j := exponents.findIdx fun u ↦ u == a ^ (p-1) % m
    let value := symbols[a]?.getD 0 - invRoot * symbolsPrevious[a % previous]?.getD 0
    (total + invRoot ^ level * invTwo * value * (j.choose degree : ℤ)) % modulus) 0) % modulus

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
/-- The first seven coefficients of the finite 7-adic projection modulo 49. -/
theorem seventh_cyclotomic_window234446 :
    (List.range 7).map (fun k ↦ moment 7 3 k 49 46 25 symbols343Twice symbols49Twice) =
      [0, 0, 0, 0, 42, 14, 29] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
/-- The first five coefficients of the finite 11-adic projection modulo 11. -/
theorem eleventh_cyclotomic_window234446 :
    (List.range 5).map (fun k ↦ moment 11 2 k 11 9 6 symbols121Twice symbols11Twice) =
      [0, 0, 0, 0, 4] := by
  decide +kernel

private theorem cyclotomic_zero_below (q n m : ℕ) [NeZero q]
    (h : ∀ k : Fin m, (((n.choose k.val : ℕ) : ZMod q)) = if k.val = 0 then 1 else 0) :
    (X : (ZMod q)[X]) ^ m ∣ (1 + X)^n - 1 := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro d hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one]
  exact sub_eq_zero.mpr (h ⟨d, hd⟩)

/-- The level-49 group-ring relation preserves degrees zero through six
modulo 49. -/
theorem seventh_cyclotomic_relation234446 :
    (X : (ZMod 49)[X]) ^ 7 ∣ (1 + X)^49 - 1 := by
  apply cyclotomic_zero_below
  decide +kernel

/-- The level-11 group-ring relation preserves degrees zero through four
modulo 11. -/
theorem eleventh_cyclotomic_relation234446 :
    (X : (ZMod 11)[X]) ^ 5 ∣ (1 + X)^11 - 1 := by
  apply cyclotomic_zero_below
  decide +kernel

/-- Representatives of the same cyclotomic group-ring element give the same
coefficients below the order at which the group relation begins. -/
theorem cyclotomic_coeff_eq_of_group_relation {R : Type*} [CommRing R]
    {A B C : R[X]} {m j : ℕ} (h : (X : R[X])^m ∣ C) (hAB : C ∣ A-B) (hj : j < m) :
    A.coeff j = B.coeff j := by
  have hz := (Polynomial.X_pow_dvd_iff.mp (h.trans hAB)) j hj
  exact sub_eq_zero.mp (by simpa only [Polynomial.coeff_sub] using hz)

open Complex Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

/-- The central value of a holomorphic continuation supplies the central-zero
input of the rank-four certificate. The winding symbol computes this value. -/
theorem weakBSD234446_iff_quadratic_of_winding_zero
    (f : CuspForm ((CongruenceSubgroup.Gamma0 234446).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hRank : Module.finrank ℤ curve234446.Point = 4)
    (hSum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n ↦ (curve234446.LFunction n : ℂ)) s)
    (hCoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (curve234446.LFunction n : ℂ))
    (hEigen : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeMatrix 234446 (by decide) = (-1 : ℂ) • (f : ℍ → ℂ))
    (hBound : ∀ n : ℕ, |(curve234446.LFunction n : ℝ)| ≤ 2 * n)
    (hPrefix : ∀ n < 901, curve234446.LFunction n = a234446Prefix n)
    (hWinding : ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation curve234446 L ∧ L 1 = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD curve234446 ↔
      (∫ t in Ioi (1 : ℝ), Real.log t ^ (2 : ℕ) * (qConductor 234446 t *
        normalizedFourier (fun n ↦ curve234446.LFunction n) (qConductor 234446 t))) = 0 := by
  apply weakBSD234446_iff_quadratic_moment f hRank hSum hCoeff hEigen hBound hPrefix
  intro L hL hOrder
  obtain ⟨L₀, hL₀, h₀⟩ := hWinding
  have hEqual := meromorphicOrderAt_congr (hL₀.hasMeromorphicContinuation.unique hL 1)
  have hOrder₀ := hEqual.trans hOrder
  rw [(hL₀.1 1).meromorphicOrderAt_eq, ENat.map_natCast_eq_zero] at hOrder₀
  exact ((hL₀.1 1).analyticOrderAt_eq_zero.mp hOrder₀ h₀).elim

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.descent234446_relation_rows_independent
#print axioms LeftToSolve.BSD.descent234446_characters_detect_products
#print axioms LeftToSolve.BSD.seventh_cyclotomic_window234446
#print axioms LeftToSolve.BSD.eleventh_cyclotomic_window234446
#print axioms LeftToSolve.BSD.seventh_cyclotomic_relation234446
#print axioms LeftToSolve.BSD.eleventh_cyclotomic_relation234446

#print axioms LeftToSolve.BSD.weakBSD234446_iff_quadratic_of_winding_zero
