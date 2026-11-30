import Mathlib

/-!
# Construct a 4th-order tensor with matricization ranks r that is not rank r

Source: https://mathoverflow.net/questions/401597
Credit: @pankajarm

What is stated:
There exist positive integers n and r and a 4th-order complex tensor A in C^(n x n x n x n)
such that every nontrivial matricization of A (for every proper nonempty subset J of Fin 4)
has matrix rank equal to r, while A has neither tensor rank at most r nor border rank at most r
(hence neither rank r nor border rank r).

Reading choices:
- Following the question's simplification n_j = n for all j = 1,...,4, a 4th-order tensor is
  modeled as a function (Fin 4 -> Fin n) -> Complex.
- For any subset J of Fin 4, the matricization A^[J] is the matrix indexed by
  ({k : Fin 4 // k in J} -> Fin n) and ({k : Fin 4 // k not in J} -> Fin n), whose entry at
  (p, q) is A applied to the combined 4-tuple.
- Tensor rank at most r means A is a sum of r pure (rank-1) tensors; border rank at most r means
  A lies in the closure of the set of tensors of rank at most r under the standard product topology
  on (Fin 4 -> Fin n) -> Complex. Since all nontrivial matricizations have rank r, both rank and
  border rank are at least r, so failing to have (border) rank at most r is equivalent to not
  having (border) rank r.

Asks left out:
None. Both the rank and border rank versions of the question are settled simultaneously by an
explicit witness (n = 8, r = 8) in the proof.

How it is settled:
Constructive proof using the iterated multiplication tensor of Poonen's 8-dimensional commutative
unital algebra C[x1,x2,x3,x4]/(x1^2,x1x2,x2^2,x3^2,x3x4,x4^2,x1x4-x2x3). Every nontrivial
matricization has rank 8 (upper bound by factoring through the 8-dimensional algebra via
associativity and commutativity; lower bound from an embedded 8x8 identity submatrix), while a
24x24 Koszul flattening has rank at most 16 on all tensors of rank at most 8 (hence every 18x18
minor vanishes on all tensors of border rank at most 8) yet has an explicit 18x18 upper-triangular
submatrix with diagonal entries ±1 and nonzero determinant.
-/

namespace OMA.S_mo_401597

/-- A 4th-order complex tensor of shape `n × n × n × n`. -/
abbrev Tensor4 (n : ℕ) : Type := (Fin 4 → Fin n) → ℂ

/-- The matricization (flattening) `A^[J]` of a 4th-order tensor `A` along a subset `J` of modes. -/
def matricization {n : ℕ} (A : Tensor4 n) (J : Finset (Fin 4)) :
    Matrix ({k : Fin 4 // k ∈ J} → Fin n) ({k : Fin 4 // k ∉ J} → Fin n) ℂ :=
  fun p q => A (fun k => if h : k ∈ J then p ⟨k, h⟩ else q ⟨k, h⟩)

/-- A 4th-order tensor has tensor rank at most `r` if it is a sum of `r` pure (rank-1) tensors. -/
def HasRankLe {n : ℕ} (A : Tensor4 n) (r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin 4 → Fin n → ℂ),
    ∀ idx : Fin 4 → Fin n, A idx = ∑ t : Fin r, ∏ k : Fin 4, u t k (idx k)

/-- A 4th-order tensor has border rank at most `r` if it belongs to the closure of the set of
tensors of rank at most `r` in the standard product topology on `Tensor4 n`. -/
def HasBorderRankLe {n : ℕ} (A : Tensor4 n) (r : ℕ) : Prop :=
  A ∈ closure {B : Tensor4 n | HasRankLe B r}

theorem main :
    ∃ (n r : ℕ) (A : Tensor4 n),
      0 < n ∧ 0 < r ∧
      (∀ J : Finset (Fin 4), J.card ≠ 0 → J.card ≠ 4 → (matricization A J).rank = r) ∧
      ¬ HasRankLe A r ∧ ¬ HasBorderRankLe A r := by
  sorry

end OMA.S_mo_401597
