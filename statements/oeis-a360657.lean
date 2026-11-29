import Mathlib

namespace OMA.S_oeis_a360657

def A : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | n+1, k+1 => A n k + ((k : ℤ)+2)*A n (k+1)

/-- A is unit lower-triangular. This recurrence solves A * B = I. -/
def B (n k : ℕ) : ℤ :=
  (if n = k then 1 else 0) - ∑ i : Fin n, A n i.val * B i.val k
termination_by n
decreasing_by exact i.isLt

def T (n k : ℕ) : ℤ :=
  if k = 0 then (if n = 0 then 1 else 0)
  else if n < k then 0
  else ∑ i ∈ Finset.range (n-k+1), B (n-k) i * A (n-1+i) (n-1)

/-- The literal transpose claim for the LU factorization in the example.
The square array has entry S(i+j+1,j+1); the lower factor has entry S(i+1,k+1). -/
theorem main :
    ∀ i j : ℕ,
      (∑ k ∈ Finset.range (i+1), (Nat.stirlingSecond (i+1) (k+1) : ℤ) * T j k) =
        (Nat.stirlingSecond (i+j+1) (j+1) : ℤ) := by
  sorry

end OMA.S_oeis_a360657
