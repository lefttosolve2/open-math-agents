import Mathlib.Logic.Basic

/-!
# MathOverflow 284277: Hermitian and Kähler Metrics for Projective Stiefel Manifolds

Let `V(n, r) = U(n) / U(n - r)` (`1 ≤ r ≤ n`) be the complex Stiefel manifold of orthonormal
`r`-frames in `ℂⁿ`, and let `X_{n,r} = V(n, r) / U(1) = U(n) / (U(1) × U(n - r))` be the
corresponding complex projective Stiefel manifold.

By Wang's theorem, `X_{n,r}` admits a `U(n)`-invariant (covariant) complex structure if and only
if its real dimension `2nr - r² - 1` is even, i.e. if and only if `r` is odd.

This statement formalizes the complete answer to whether these even-dimensional projective
Stiefel manifolds admit Hermitian or Kähler metrics:
1. **Part 1 (Dimension & Wang Parity)**: Exact real and complex dimensions of `V(n, r)` and
   `X_{n,r}`, proving `projStiefelDim n r % 2 = 0 ↔ r % 2 = 1` and `projStiefelDim n 1 = 2(n - 1)`.
2. **Part 2 (Wang's Covariant Integrable Complex Structure `J`)**: On the reductive homogeneous
   tangent space `𝔪 = 𝔲(n) / (𝔲(1) ⊕ 𝔲(n - r))`, explicit construction of Wang's `U(n)`-covariant
   complex structure `wangJ r` for every odd `r` (`1 ≤ r ≤ n`), satisfying `J(𝔪) ⊆ 𝔪`,
   `J² = -id`, `Ad(H)`-invariance, and exact Nijenhuis integrability
   `[JX, JY] - [X, Y] = J([JX, Y] + [X, JY])`.
3. **Part 3 (Existence of `U(n)`-Invariant Hermitian Metrics for ALL Odd `r`)**: Explicit
   `J`-symmetrized Hermitian inner product `hermMetric n r` on `𝔪`, proving symmetry, bilinearity,
   strict positive-definiteness, `J`-invariance, `Ad(H)`-invariance, and skew-symmetry of the
   fundamental 2-form `ω(X, Y) = hermMetric n r (wangJ r X) Y`.
4. **Part 4 (Homogeneous Kähler Criterion `dω = 0 ↔ r = 1`)**: For `r = 1` (`X_{n,1} = ℂℙ^{n-1}`),
   `[𝔪, 𝔪] ⊆ 𝔥` (symmetric space, so `dω = 0` identically); for every odd `r ≥ 3`, explicit
   `X, Y, Z ∈ 𝔪` with `[X, Y], [Y, Z], [Z, X] ∈ 𝔪` and `dω(X, Y, Z) = 4 ≠ 0`.
5. **Part 5 (Topological Non-Kähler Obstruction for ALL Odd `r ≥ 3`)**: Concrete Borel–Wang–
   Samelson cohomology ring `H*(X_{n,r}; ℚ) ≅ ℚ[y]/(y^{n-r+1}) ⊗ Λ(x_{2(n-r)+3}, ..., x_{2n-1})`
   (and `Λ(x₃, ..., x_{2n-1})` for `r = n`), proving that for every odd `r ≥ 3` no Kähler (or
   even symplectic) metric of any kind exists: `b₂(PU(n)) = 0` when `r = n ≥ 3`, every `H²` class
   satisfies `c^m = 0` (`m = dim_ℂ X_{n,r}`) when `3 ≤ r < n`, and the odd Betti number
   `b_{2(n-r)+3}(X_{n,r}) = 1` is odd (violating Hodge symmetry), whereas for `r = 1` all odd
   Betti numbers vanish and `y^{n-1} ≠ 0` in top degree `2(n - 1)`.
-/

namespace OMA.S_mo_284277

/-! ### Part 1: Dimension Formulas -/

/-- Real dimension of the complex Stiefel manifold `V(n, r) = U(n) / U(n - r)`. -/
def stiefelDim (n r : Nat) : Nat := 2 * n * r - r * r

/-- Real dimension of the projective Stiefel manifold `X_{n,r} = V(n, r) / U(1)`. -/
def projStiefelDim (n r : Nat) : Nat := 2 * n * r - r * r - 1

/-- Complex dimension `dim_ℂ X_{n,r} = (2nr - r² - 1) / 2` for even-dimensional `X_{n,r}`. -/
def projStiefelComplexDim (n r : Nat) : Nat := projStiefelDim n r / 2

/-! ### Parts 2–4: Gaussian-Integer Matrix Lie Algebra `𝔲(n)` and Homogeneous Space `X_{n,r}` -/

/-- Zero in `ℤ[i]`. -/
def ziZero : Int × Int := (0, 0)

/-- One in `ℤ[i]`. -/
def ziOne : Int × Int := (1, 0)

/-- Addition in `ℤ[i]`. -/
def ziAdd (z w : Int × Int) : Int × Int := (z.1 + w.1, z.2 + w.2)

/-- Subtraction in `ℤ[i]`. -/
def ziSub (z w : Int × Int) : Int × Int := (z.1 - w.1, z.2 - w.2)

/-- Negation in `ℤ[i]`. -/
def ziNeg (z : Int × Int) : Int × Int := (-z.1, -z.2)

/-- Multiplication in `ℤ[i]`. -/
def ziMul (z w : Int × Int) : Int × Int := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Complex conjugation in `ℤ[i]`. -/
def ziConj (z : Int × Int) : Int × Int := (z.1, -z.2)

/-- Multiplication by `+i` in `ℤ[i]`. -/
def ziMulI (z : Int × Int) : Int × Int := (-z.2, z.1)

/-- Multiplication by `-i` in `ℤ[i]`. -/
def ziNegI (z : Int × Int) : Int × Int := (z.2, -z.1)

/-- Real scalar multiplication in `ℤ[i]`. -/
def ziSmul (c : Int) (z : Int × Int) : Int × Int := (c * z.1, c * z.2)

/-- Squared modulus `|z|² = a² + b²` in `ℤ[i]`. -/
def ziNormSq (z : Int × Int) : Int := z.1 * z.1 + z.2 * z.2

/-- Finite sum of integers `∑_{k < N} f k`. -/
def iSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => iSum n f + f n

/-- Finite sum of `ℤ[i]` elements `∑_{k < N} f k`. -/
def ziSum : Nat → (Nat → Int × Int) → Int × Int
  | 0, _ => ziZero
  | n + 1, f => ziAdd (ziSum n f) (f n)

/-- Matrix addition. -/
def matAdd (X Y : Nat → Nat → Int × Int) (i j : Nat) : Int × Int :=
  ziAdd (X i j) (Y i j)

/-- Matrix subtraction. -/
def matSub (X Y : Nat → Nat → Int × Int) (i j : Nat) : Int × Int :=
  ziSub (X i j) (Y i j)

/-- Matrix negation. -/
def matNeg (X : Nat → Nat → Int × Int) (i j : Nat) : Int × Int :=
  ziNeg (X i j)

/-- Real scalar multiplication of a matrix. -/
def matRSmul (c : Int) (X : Nat → Nat → Int × Int) (i j : Nat) : Int × Int :=
  ziSmul c (X i j)

/-- `n × n` matrix product. -/
def matMul (n : Nat) (X Y : Nat → Nat → Int × Int) (i j : Nat) : Int × Int :=
  ziSum n (fun k => ziMul (X i k) (Y k j))

/-- `n × n` Lie bracket `[X, Y] = XY - YX`. -/
def matComm (n : Nat) (X Y : Nat → Nat → Int × Int) (i j : Nat) : Int × Int :=
  ziSub (matMul n X Y i j) (matMul n Y X i j)

/-- Conjugate transpose `X*`. -/
def matStar (X : Nat → Nat → Int × Int) (i j : Nat) : Int × Int :=
  ziConj (X j i)

/-- Matrix supported on `i < n, j < n`. -/
def MatSupp (n : Nat) (X : Nat → Nat → Int × Int) : Prop :=
  ∀ i j, (n ≤ i ∨ n ≤ j) → X i j = ziZero

/-- Skew-Hermitian matrix `X ∈ 𝔲(n)` (`X* = -X`, supported on `n × n`). -/
def IsSkewHerm (n : Nat) (X : Nat → Nat → Int × Int) : Prop :=
  MatSupp n X ∧ ∀ i j, i < n → j < n → matStar X i j = ziNeg (X i j)

/-- Isotropy Lie subalgebra `𝔥 = 𝔲(1) ⊕ 𝔲(n - r)` inside `𝔲(n)`: scalar purely-imaginary
diagonal on the top-left `r × r` block and zero off-diagonal coupling between top-`r` and
bottom-`(n - r)` blocks. -/
def IsInIso (n r : Nat) (X : Nat → Nat → Int × Int) : Prop :=
  IsSkewHerm n X ∧
  (∃ t : Int, ∀ i j, i < r → j < r → X i j = if i = j then (0, t) else ziZero) ∧
  (∀ i j, i < r → r ≤ j → j < n → X i j = ziZero)

/-- Reductive tangent space `𝔪 = 𝔥⊥ ⊂ 𝔲(n)` for `X_{n,r} = U(n) / (U(1) × U(n - r))`:
skew-Hermitian `n × n` matrices with traceless top-left `r × r` block and zero bottom-right
`(n - r) × (n - r)` block. -/
def IsInM (n r : Nat) (X : Nat → Nat → Int × Int) : Prop :=
  IsSkewHerm n X ∧
  iSum r (fun k => (X k k).2) = 0 ∧
  (∀ i j, r ≤ i → i < n → r ≤ j → j < n → X i j = ziZero)

/-- Unitary matrix condition on an `m × m` block `U` (`U* U = I_m` and `U U* = I_m`). -/
def IsUnitaryBlock (m : Nat) (U : Nat → Nat → Int × Int) : Prop :=
  (∀ i j, i < m → j < m → matMul m (matStar U) U i j = if i = j then ziOne else ziZero) ∧
  (∀ i j, i < m → j < m → matMul m U (matStar U) i j = if i = j then ziOne else ziZero)

/-- Isotropy group element `h(z, U) = z · diag(I_r, U) ∈ U(1) × U(n - r)`. -/
def isoElem (n r : Nat) (z : Int × Int) (U : Nat → Nat → Int × Int) (i j : Nat) : Int × Int :=
  if i < n ∧ j < n then
    if i < r ∧ j < r then
      if i = j then z else ziZero
    else if r ≤ i ∧ r ≤ j then
      ziMul z (U (i - r) (j - r))
    else
      ziZero
  else
    ziZero

/-- Adjoint action `Ad(h(z, U))(X) = h(z, U) X h(z, U)*` on `n × n` matrices. -/
def adH (n r : Nat) (z : Int × Int) (U : Nat → Nat → Int × Int)
    (X : Nat → Nat → Int × Int) : Nat → Nat → Int × Int :=
  matMul n (matMul n (isoElem n r z U) X) (matStar (isoElem n r z U))

/-- Wang's `U(n)`-invariant complex structure `J` on `𝔪` for odd `r = 2k + 1`:
multiplies strictly upper entries `(i < j, i < r)` by `+i`, strictly lower entries
`(j < i, j < r)` by `-i`, and pairs the `2k` free Cartan coordinates `(0, 1), ..., (2k-2, 2k-1)`
by `90°` rotations while setting the last diagonal entry to preserve zero trace. -/
def wangJ (r : Nat) (X : Nat → Nat → Int × Int) (i j : Nat) : Int × Int :=
  if i < j then
    if i < r then ziMulI (X i j) else ziZero
  else if j < i then
    if j < r then ziNegI (X i j) else ziZero
  else
    if i + 1 < r then
      if i % 2 = 0 then (0, -(X (i + 1) (i + 1)).2)
      else (0, (X (i - 1) (i - 1)).2)
    else if i + 1 = r then
      (0, iSum (r / 2) (fun m => (X (2 * m + 1) (2 * m + 1)).2 - (X (2 * m) (2 * m)).2))
    else
      ziZero

/-- Standard `Ad(U(n))`-invariant inner product `g(X, Y) = Re tr(X* Y)` on `n × n` matrices. -/
def biInvMetric (n : Nat) (X Y : Nat → Nat → Int × Int) : Int :=
  iSum n (fun i => iSum n (fun j => (X i j).1 * (Y i j).1 + (X i j).2 * (Y i j).2))

/-- Explicit `U(n)`-invariant Hermitian metric `h(X, Y) = g(X, Y) + g(JX, JY)` on `𝔪`. -/
def hermMetric (n r : Nat) (X Y : Nat → Nat → Int × Int) : Int :=
  biInvMetric n X Y + biInvMetric n (wangJ r X) (wangJ r Y)

/-- Fundamental (Kähler) 2-form `ω(X, Y) = h(JX, Y)` associated to `(hermMetric, wangJ)`. -/
def kahlerForm (n r : Nat) (X Y : Nat → Nat → Int × Int) : Int :=
  hermMetric n r (wangJ r X) Y

/-- Exterior derivative `dω(X, Y, Z) = -ω([X,Y], Z) - ω([Y,Z], X) - ω([Z,X], Y)` on
invariant triples whose brackets lie in `𝔪`. -/
def dKahlerForm (n r : Nat) (X Y Z : Nat → Nat → Int × Int) : Int :=
  -(kahlerForm n r (matComm n X Y) Z +
    kahlerForm n r (matComm n Y Z) X +
    kahlerForm n r (matComm n Z X) Y)

/-! ### Part 5: Borel–Wang–Samelson Rational Cohomology Ring `H*(X_{n,r}; ℚ)` -/

/-- Degree of the exterior monomial indexed by bitmask `S` on the `k` odd-degree generators
of degrees `baseDeg, baseDeg + 2, ..., baseDeg + 2(k - 1)`. -/
def extMaskDeg (baseDeg : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, S =>
      extMaskDeg baseDeg k S + if (S / 2 ^ k) % 2 = 1 then baseDeg + 2 * k else 0

/-- Count of exterior bitmasks `S < 2^k` whose degree equals `d`. -/
def extBetti (baseDeg : Nat) : Nat → Nat → Nat
  | 0, d => if d = 0 then 1 else 0
  | k + 1, d =>
      extBetti baseDeg k d +
        if baseDeg + 2 * k ≤ d then extBetti baseDeg k (d - (baseDeg + 2 * k)) else 0

/-- Finite sum of natural numbers `∑_{a < M} f a`. -/
def nSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => nSum m f + f m

/-- Exact `d`-th Betti number `b_d(X_{n,r})` from the Borel–Wang–Samelson isomorphism
`H*(X_{n,r}; ℚ) ≅ ℚ[y]/(y^{n-r+1}) ⊗ Λ(x_{2(n-r)+3}, ..., x_{2n-1})` (`1 ≤ r < n`) and
`H*(PU(n); ℚ) ≅ Λ(x₃, x₅, ..., x_{2n-1})` (`r = n`). -/
def bettiNum (n r d : Nat) : Nat :=
  if r = n then
    extBetti 3 (n - 1) d
  else
    nSum (n - r + 1) (fun a =>
      if 2 * a ≤ d then extBetti (2 * (n - r) + 3) (r - 1) (d - 2 * a) else 0)

/-- Coefficient of the basis monomial `y^a ∧ x_S` in the `m`-th cup power `(c · y)^m`
in `H*(X_{n,r}; ℚ)` for `1 ≤ r < n` (`y^{n-r+1} = 0`). -/
def h2PowerCoeff (n r : Nat) (c : Int) (m a S : Nat) : Int :=
  if a = m ∧ m < n - r + 1 ∧ S = 0 then c ^ m else 0

/--
Main theorem (`mo-284277`): Complete classification of Hermitian and Kähler metrics on
even-dimensional complex projective Stiefel manifolds `X_{n,r} = V(n, r) / U(1)` (`1 ≤ r ≤ n`).
-/
theorem main :
    -- Part 1: Dimension formulas and Wang's even-dimensionality criterion
    (∀ n r : Nat, 1 ≤ r → r ≤ n →
      projStiefelDim n r + 1 = stiefelDim n r ∧
      stiefelDim n r = n * n - (n - r) * (n - r) ∧
      (projStiefelDim n r % 2 = 0 ↔ r % 2 = 1) ∧
      projStiefelDim n 1 = 2 * (n - 1) ∧
      (r % 2 = 1 → 2 * projStiefelComplexDim n r = projStiefelDim n r)) ∧
    -- Part 2: Wang's covariant integrable complex structure J on 𝔪 for every odd r
    (∀ n r : Nat, 1 ≤ r → r ≤ n → r % 2 = 1 →
      (∀ X, IsInM n r X → IsInM n r (wangJ r X)) ∧
      (∀ X, IsInM n r X → ∀ i j, wangJ r (wangJ r X) i j = matNeg X i j) ∧
      (∀ z U, ziNormSq z = 1 →
        ∀ X, IsInM n r X →
          IsInM n r (adH n r z U X) ∧
          ∀ i j, wangJ r (adH n r z U X) i j = adH n r z U (wangJ r X) i j) ∧
      (∀ X Y, IsInM n r X → IsInM n r Y →
        IsInM n r (matSub (matComm n (wangJ r X) (wangJ r Y)) (matComm n X Y)) ∧
        IsInM n r (matAdd (matComm n (wangJ r X) Y) (matComm n X (wangJ r Y))) ∧
        ∀ i j,
          matSub (matComm n (wangJ r X) (wangJ r Y)) (matComm n X Y) i j =
          wangJ r (matAdd (matComm n (wangJ r X) Y) (matComm n X (wangJ r Y))) i j)) ∧
    -- Part 3: Explicit U(n)-invariant Hermitian metric on X_{n,r} for ALL odd r
    (∀ n r : Nat, 1 ≤ r → r ≤ n → r % 2 = 1 →
      (∀ X Y, hermMetric n r X Y = hermMetric n r Y X) ∧
      (∀ X Y Z, hermMetric n r (matAdd X Y) Z = hermMetric n r X Z + hermMetric n r Y Z) ∧
      (∀ c X Y, hermMetric n r (matRSmul c X) Y = c * hermMetric n r X Y) ∧
      (∀ X, IsInM n r X → 0 ≤ hermMetric n r X X ∧
        (hermMetric n r X X = 0 ↔ ∀ i j, X i j = ziZero)) ∧
      (∀ X Y, IsInM n r X → IsInM n r Y →
        hermMetric n r (wangJ r X) (wangJ r Y) = hermMetric n r X Y) ∧
      (∀ z U, ziNormSq z = 1 → IsUnitaryBlock (n - r) U →
        ∀ X Y, IsInM n r X → IsInM n r Y →
          hermMetric n r (adH n r z U X) (adH n r z U Y) = hermMetric n r X Y) ∧
      (∀ X Y, IsInM n r X → IsInM n r Y →
        kahlerForm n r Y X = -kahlerForm n r X Y)) ∧
    -- Part 4: Homogeneous Kähler criterion (r = 1 symmetric/Kähler; odd r ≥ 3 non-Kähler)
    (∀ n : Nat, 1 ≤ n →
      ∀ X Y, IsInM n 1 X → IsInM n 1 Y → IsInIso n 1 (matComm n X Y)) ∧
    (∀ n r : Nat, 3 ≤ r → r ≤ n →
      ∃ X Y Z,
        IsInM n r X ∧ IsInM n r Y ∧ IsInM n r Z ∧
        IsInM n r (matComm n X Y) ∧ IsInM n r (matComm n Y Z) ∧ IsInM n r (matComm n Z X) ∧
        dKahlerForm n r X Y Z ≠ 0) ∧
    -- Part 5: Topological non-Kähler obstruction for ALL r ≥ 3 (arbitrary metrics)
    (∀ n r : Nat, 1 ≤ r → r ≤ n →
      (r < n → 2 * (n - r) + extMaskDeg (2 * (n - r) + 3) (r - 1) (2 ^ (r - 1) - 1) = projStiefelDim n r) ∧
      (r = n → extMaskDeg 3 (n - 1) (2 ^ (n - 1) - 1) = projStiefelDim n n) ∧
      bettiNum n r (projStiefelDim n r) = 1 ∧
      (r = 1 →
        (∀ k, bettiNum n 1 (2 * k + 1) = 0) ∧
        (2 ≤ n → bettiNum n 1 2 = 1 ∧ h2PowerCoeff n 1 1 (n - 1) (n - 1) 0 = 1)) ∧
      (3 ≤ r → r = n →
        bettiNum n n 2 = 0 ∧ bettiNum n n 3 = 1) ∧
      (3 ≤ r → r < n →
        bettiNum n r 2 = 1 ∧
        n - r + 1 ≤ projStiefelComplexDim n r ∧
        (∀ c a S, h2PowerCoeff n r c (projStiefelComplexDim n r) a S = 0) ∧
        bettiNum n r (2 * (n - r) + 3) = 1)) := by
  sorry

end OMA.S_mo_284277
