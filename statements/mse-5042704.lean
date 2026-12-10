import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Math StackExchange 5042704: Explicit recovery of a U(2) representation and Lie algebra homomorphism from its Schur character

Source: https://math.stackexchange.com/questions/5042704
Title: Is there a standard algorithm to recover a representation of U(n) from its character?

Given a polynomial character of U(2) (more generally GL_2 over any commutative ring R) decomposed
in the Schur polynomial basis as `chi(z1, z2) = sum_{(l1, l2) in specs} s_{(l1, l2)}(z1, z2)`
(with `l2 <= l1`), we give an explicit constructive algorithm recovering:
1. The block-diagonal matrix representation `Pi : Matrix (Fin 2) (Fin 2) R -> Matrix (Fin m) (Fin m) R`
   of dimension `m = chi(1, 1) = sum (l1 - l2 + 1)`, built from `det(g)^l2 * Sym^(l1 - l2)(g)`.
2. The associated block-diagonal Lie algebra representation
   `pi : Matrix (Fin 2) (Fin 2) R -> Matrix (Fin m) (Fin m) R`.

We prove:
- `Pi` is a multiplicative representation (`Pi(I_2) = I_m`, `Pi(g * h) = Pi(g) * Pi(h)`),
  hence restricts to a group homomorphism `GL_2(R) -> GL_m(R)` (and `U(2) -> GL_m(C)`).
- Its trace on any diagonal matrix `diag(z1, z2)` — and more generally on any matrix conjugate
  to `diag(z1, z2)` (such as every unitary matrix in `U(2)`) — equals the character `chi(z1, z2)`.
- Its dimension `m` equals `chi(1, 1)`.
- `pi` is an `R`-linear Lie algebra homomorphism (`pi([X, Y]) = [pi(X), pi(Y)]`).
-/

namespace OMA.S_mse_5042704

/-- The 2-variable Schur polynomial `s_{(l1, l2)}(z1, z2)` for a 2-row Young diagram `l2 <= l1`. -/
def schur2 {R : Type*} [CommRing R] (l1 l2 : ℕ) (z1 z2 : R) : R :=
  (z1 * z2) ^ l2 * ∑ k ∈ Finset.range (l1 - l2 + 1), z1 ^ k * z2 ^ (l1 - l2 - k)

/-- Total character `chi(z1, z2) = sum_{(l1, l2) in specs} s_{(l1, l2)}(z1, z2)`. -/
def charSum {R : Type*} [CommRing R] (specs : List (ℕ × ℕ)) (z1 z2 : R) : R :=
  (specs.map fun p => schur2 p.1 p.2 z1 z2).sum

/-- Dimension `m = sum_{(l1, l2) in specs} (l1 - l2 + 1)` of the block-diagonal representation. -/
def totalDim (specs : List (ℕ × ℕ)) : ℕ :=
  (specs.map fun p => p.1 - p.2 + 1).sum

/-- Explicit matrix of the `d`-th symmetric power `Sym^d(g)` for `g : Matrix (Fin 2) (Fin 2) R`. -/
def symPowMat {R : Type*} [CommRing R] (d : ℕ) (g : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j =>
    ∑ r ∈ Finset.range (d + 1),
      if r ≤ i.val ∧ r ≤ j.val ∧ j.val - r ≤ d - i.val then
        ((Nat.choose i.val r * Nat.choose (d - i.val) (j.val - r) : ℕ) : R) *
          g 0 0 ^ r * g 0 1 ^ (i.val - r) *
          g 1 0 ^ (j.val - r) * g 1 1 ^ (d - i.val - (j.val - r))
      else 0

/-- Irreducible polynomial representation `Pi_{(l1, l2)}(g) = det(g)^l2 * Sym^(l1 - l2)(g)`. -/
def irrepMat {R : Type*} [CommRing R] (l1 l2 : ℕ) (g : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (l1 - l2 + 1)) (Fin (l1 - l2 + 1)) R :=
  ((g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ l2) • symPowMat (l1 - l2) g

/-- Differential `dSym^d(X)` of the `d`-th symmetric power representation on `gl_2(R)`. -/
def dSymPowMat {R : Type*} [CommRing R] (d : ℕ) (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j =>
    if j.val = i.val then
      (i.val : R) * X 0 0 + ((d - i.val : ℕ) : R) * X 1 1
    else if j.val + 1 = i.val then
      (i.val : R) * X 0 1
    else if j.val = i.val + 1 then
      ((d - i.val : ℕ) : R) * X 1 0
    else 0

/-- Irreducible Lie algebra representation `pi_{(l1, l2)}(X) = l2 * tr(X) * I + dSym^(l1 - l2)(X)`. -/
def irrepLieMat {R : Type*} [CommRing R] (l1 l2 : ℕ) (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (l1 - l2 + 1)) (Fin (l1 - l2 + 1)) R :=
  ((l2 : R) * (X 0 0 + X 1 1)) • (1 : Matrix (Fin (l1 - l2 + 1)) (Fin (l1 - l2 + 1)) R) +
    dSymPowMat (l1 - l2) X

/-- Block-diagonal composition of two square matrices indexed by `Fin a` and `Fin b` into `Fin (a + b)`. -/
def blockDiagFin {R : Type*} [CommRing R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

/-- Block-diagonal group representation `Pi` assembled from a list of 2-row Young diagrams. -/
def blockRepMat {R : Type*} [CommRing R] :
    (specs : List (ℕ × ℕ)) → Matrix (Fin 2) (Fin 2) R →
      Matrix (Fin (totalDim specs)) (Fin (totalDim specs)) R
  | [], _ => Matrix.of fun i _ => i.elim0
  | (l1, l2) :: rest, g => blockDiagFin (irrepMat l1 l2 g) (blockRepMat rest g)

/-- Block-diagonal Lie algebra representation `pi` assembled from a list of 2-row Young diagrams. -/
def blockLieMat {R : Type*} [CommRing R] :
    (specs : List (ℕ × ℕ)) → Matrix (Fin 2) (Fin 2) R →
      Matrix (Fin (totalDim specs)) (Fin (totalDim specs)) R
  | [], _ => Matrix.of fun i _ => i.elim0
  | (l1, l2) :: rest, X => blockDiagFin (irrepLieMat l1 l2 X) (blockLieMat rest X)

/-- Main theorem: the explicit block-diagonal algorithm recovers a multiplicative representation
`Pi` and an `R`-linear Lie algebra homomorphism `pi` of dimension `m = chi(1, 1)` whose trace on
every matrix conjugate to `diag(z1, z2)` equals the Schur character `chi(z1, z2)`. -/
theorem main :
    ∀ {R : Type} [CommRing R] (specs : List (ℕ × ℕ)),
      ((totalDim specs : ℕ) : R) = charSum specs 1 1 ∧
      blockRepMat specs (1 : Matrix (Fin 2) (Fin 2) R) = 1 ∧
      (∀ g h : Matrix (Fin 2) (Fin 2) R,
        blockRepMat specs (g * h) = blockRepMat specs g * blockRepMat specs h) ∧
      (∀ (z1 z2 : R) (g P Pinv : Matrix (Fin 2) (Fin 2) R),
        P * Pinv = 1 → Pinv * P = 1 →
        g = P * Matrix.diagonal ![z1, z2] * Pinv →
        Matrix.trace (blockRepMat specs g) = charSum specs z1 z2) ∧
      (∀ X Y : Matrix (Fin 2) (Fin 2) R,
        blockLieMat specs (X + Y) = blockLieMat specs X + blockLieMat specs Y) ∧
      (∀ (c : R) (X : Matrix (Fin 2) (Fin 2) R),
        blockLieMat specs (c • X) = c • blockLieMat specs X) ∧
      (∀ X Y : Matrix (Fin 2) (Fin 2) R,
        blockLieMat specs (X * Y - Y * X) =
          blockLieMat specs X * blockLieMat specs Y -
          blockLieMat specs Y * blockLieMat specs X) := by
  sorry

end OMA.S_mse_5042704
