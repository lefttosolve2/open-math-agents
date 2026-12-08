import Mathlib

/-!
# Cyclic factorizations of the finite general linear groups GL_n(F_q)
Source: https://mathoverflow.net/questions/316434
The asker calls a tuple (A_1,...,A_k) of subsets of a finite group G a factorization of G if G = A_1...A_k
and |A_1|...|A_k| = |G|; it is cyclic if every A_i = {a_i^j : 0 <= j < |A_i|} for some a_i in A_i.
Problem C asks whether every finite group has a cyclic factorization (the asker records solvable and alternating
groups as known).  The claim below: for every finite field K and every n, the group GL_n(K) has a cyclic
factorization.  A Singer cycle gives a cyclic transversal of the stabiliser of a vector, and the stabiliser is an
extension of GL_{n-1}(K) by an elementary abelian group.
-/

open scoped Pointwise

namespace OMA.S_mo_316434

/-- `A` is a cyclic factorization of the group `G`: the pointwise product `A 0 * ... * A (k-1)` is `G`,
the cardinalities multiply to `|G|`, and each `A i` is `{a ^ j | j < |A i|}` for some `a ∈ A i`. -/
def IsCyclicFactorization {G : Type*} [Group G] {k : ℕ} (A : Fin k → Set G) : Prop :=
  (List.ofFn A).prod = Set.univ ∧ ∏ i, (A i).ncard = Nat.card G ∧
    ∀ i, ∃ a ∈ A i, A i = (fun j : ℕ => a ^ j) '' Set.Iio (A i).ncard

theorem main : ∀ (K : Type) [Field K] [Finite K] (n : ℕ),
    ∃ (k : ℕ) (A : Fin k → Set (Matrix.GeneralLinearGroup (Fin n) K)), IsCyclicFactorization A := by
  sorry

end OMA.S_mo_316434
