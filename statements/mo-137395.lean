import Mathlib

namespace OMA.S_mo_137395

/-!
MathOverflow 137395: Iterated Reduced Tensor Power of Graded Vector spaces
https://mathoverflow.net/questions/137395

For a positively graded vector space `V` with graded dimension `d : ℕ → ℕ` (`d 0 = 0`),
the degree-`n` dimension of the `k`-th tensor power `V^{⊗ k}` is `tensorPowDim d k n`,
and the degree-`n` dimension of the reduced tensor power `T̄(V) = ⨁_{k ≥ 1} V^{⊗ k}` is
`redTensorDim d n = ∑ k ∈ Finset.Icc 1 n, tensorPowDim d k n`.

We refute the conjecture that `T̄(T̄(V)) ≅ T̄(V)` as graded vector spaces by taking `V`
to be 1-dimensional in degree 1 (`d₀ n = if n = 1 then 1 else 0`):
1. For all `n ≥ 1`, `redTensorDim d₀ n = 1`.
2. For all `n ≥ 1`, `redTensorDim (redTensorDim d₀) n = 2 ^ (n - 1)` (number of compositions of `n`).
3. Consequently, `redTensorDim (redTensorDim d₀) ≠ redTensorDim d₀` (already differing at degree 2: `2 ≠ 1`).
-/

def tensorPowDim (d : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ i ∈ Finset.range (n + 1), d i * tensorPowDim d k (n - i)

def redTensorDim (d : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, tensorPowDim d k n

def degOneDim (n : ℕ) : ℕ :=
  if n = 1 then 1 else 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → redTensorDim degOneDim n = 1) ∧
    (∀ n : ℕ, 1 ≤ n → redTensorDim (redTensorDim degOneDim) n = 2 ^ (n - 1)) ∧
    (redTensorDim (redTensorDim degOneDim) ≠ redTensorDim degOneDim) := by
  sorry

end OMA.S_mo_137395
