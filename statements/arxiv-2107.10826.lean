import Mathlib

/-!
# Frozen coefficients under quiver mutation

Michael Chmutov, Pakawut Jiradilok, and James Stevens,
*Double Rim Hook Cluster Algebras*, Lemma 9.3.
https://arxiv.org/abs/2107.10826

Represent the arrows of the finite quiver by their signed multiplicities.
When the only arrow between the distinct mutable vertices B and A points
from B to A and every frozen arrow at A points out, mutation at A
inverts its frozen coefficient and multiplies B's by A's old coefficient.
-/

namespace OMA.S_arxiv_2107_10826

def mutate {V : Type*} [DecidableEq V] (Q : V → V → ℤ) (A : V) (i j : V) : ℤ :=
  if i = A ∨ j = A then -Q i j
  else Q i j + max (Q i A) 0 * max (Q A j) 0 - max (-Q i A) 0 * max (-Q A j) 0

noncomputable def frozenCoeff {V G : Type*} [CommGroup G]
    (Q : V → V → ℤ) (F : Finset V) (f : V → G) (i : V) : G :=
  ∏ j ∈ F, f j ^ Q i j

theorem main : ∀ {V G : Type*} [DecidableEq V] [CommGroup G]
    (Q : V → V → ℤ) (hQ : ∀ i j, Q i j = -Q j i)
    (F : Finset V) (f : V → G) (A B : V) (hAB : A ≠ B)
    (hA : A ∉ F) (hB : B ∉ F) (hBA : Q B A = 1)
    (hout : ∀ j ∈ F, 0 ≤ Q A j),
    frozenCoeff (mutate Q A) F f A = (frozenCoeff Q F f A)⁻¹ ∧
    frozenCoeff (mutate Q A) F f B = frozenCoeff Q F f A * frozenCoeff Q F f B := by
  sorry

end OMA.S_arxiv_2107_10826
