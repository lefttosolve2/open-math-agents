import Mathlib

/-!
# Identities for a Laurent-polynomial matrix and its inverse

Source: https://arxiv.org/abs/2611.31887, Lemma 3.2, by Pham The Nhan.

In the rank-two matrix representation, the matrix has determinant one,
its inverse is the prescribed adjugate, and multiplication by the
Laurent variable intertwines the matrix and its inverse. The entries
satisfy the same identities over any commutative ring.
-/

namespace OMA.S_arxiv_2611_31887

def p {R : Type} [CommRing R] (u σ : R) : R := 1 + (2 * u - 1) * σ + u ^ 2 * σ ^ 2
def r {R : Type} [CommRing R] (u σ : R) : R := u - 1 + u ^ 2 * σ
def s {R : Type} [CommRing R] (u σ : R) : R := 1 - u ^ 2 * σ
def w {R : Type} [CommRing R] (u σ : R) : R := u ^ 2 * σ - (u - 1) ^ 2
def q {R : Type} [CommRing R] (u σ : R) : R := 2 + σ * w u σ

def matrixA {R : Type} [CommRing R] (u σ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![p u σ, -σ * r u σ; r u σ, s u σ]

def matrixB {R : Type} [CommRing R] (u σ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![s u σ, σ * r u σ; -r u σ, p u σ]

def matrixJ {R : Type} [CommRing R] (σ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, σ; 1, 0]

theorem main :
    ∀ (R : Type) [CommRing R] (u σ : R),
      let A := matrixA u σ
      let B := matrixB u σ
      let J := matrixJ σ
      A.det = 1 ∧ A * B = 1 ∧ B * A = 1 ∧
      A + B = q u σ • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      (A - 1) ^ 2 = (σ * w u σ) • A ∧ J * A = B * J := by
  sorry

end OMA.S_arxiv_2611_31887