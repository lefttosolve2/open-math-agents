import Mathlib

/-!
# A347699: inequivalent `k × (n-k)` 0,1 matrices with a 1 in every column

Source: https://oeis.org/A347699
Credit: @ssepic

A347699 is the triangle read by rows: for `n ≥ 1`, `0 ≤ k ≤ n-1`, `T(n,k)` is (for `k ≥ 1`) the
number of inequivalent `k × (n-k)` 0,1 matrices having at least one 1 in each column. (The entries
with `k = 0` are fixed by convention; the data has `T(n,0) = 1`.)

The conjecture in the entry: "this is essentially the same as the triangle in A055080, except that
the 1's at the ends of the rows in A055080 have been moved to the start of the rows."
A055080 is the triangle `A055080(n,k)`, `k = 1..n`, the number of `k`-member minimal covers of an
unlabeled `n`-set; its row `n` ends with `A055080(n,n) = 1`. Moving that final 1 to the start of the
row turns row `n` into `1, A055080(n,1), …, A055080(n,n-1)`, so the conjecture says exactly:
`T(n,k) = A055080(n,k)` for all `n ≥ 1` and `1 ≤ k ≤ n-1` (the moved 1 is the `k = 0` entry).

Conventions:
* Two `k × m` matrices are equivalent when one is obtained from the other by permuting rows and
  permuting columns (the usual OEIS meaning of "inequivalent" for 0,1 matrices).
* A `k`-member cover of `Fin n` is a finset of `k` distinct subsets whose union is `Fin n`; it is
  minimal when removing any one member leaves a family that no longer covers. Two covers of the
  unlabeled set are the same when a permutation of `Fin n` carries one onto the other.
* Each count is the number of equivalence classes, written as the number of distinct classes
  `{y | x ≈ y}` (the relations are equivalence relations).

Sanity check (brute force over the same definitions, outside Lean): for `n ≤ 6` both sides give the
rows `1`, `1 2`, `1 4 3`, `1 6 9 4`, `1 9 23 17 5` of the data (for `k = 1..n-1`).
-/

namespace OMA.S_oeis_a347699

/-- `k × m` 0,1 matrices with at least one 1 in each column. -/
def ColCovering (k m : ℕ) : Type := {M : Fin k → Fin m → Bool // ∀ j, ∃ i, M i j = true}

/-- Equivalence of matrices under row and column permutations. -/
def MatEquiv {k m : ℕ} (M N : ColCovering k m) : Prop :=
  ∃ (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)), ∀ i j, N.1 i j = M.1 (σ i) (τ j)

/-- `T(n,k)` for `k ≥ 1`: the number of inequivalent `k × (n-k)` 0,1 matrices with a 1 in each
column. -/
noncomputable def T (n k : ℕ) : ℕ :=
  (Set.range (fun M : ColCovering k (n - k) => {N | MatEquiv M N})).ncard

/-- `k`-member minimal covers of `Fin n`. -/
def MinimalCover (n k : ℕ) : Type :=
  {F : Finset (Finset (Fin n)) //
    F.card = k ∧ F.sup id = Finset.univ ∧ ∀ B ∈ F, (F.erase B).sup id ≠ Finset.univ}

/-- Two covers are isomorphic when a permutation of the ground set carries one onto the other. -/
def CoverIso {n k : ℕ} (F G : MinimalCover n k) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), G.1 = F.1.image (fun B => B.map σ.toEmbedding)

/-- `A055080(n,k)`: the number of `k`-member minimal covers of an unlabeled `n`-set. -/
noncomputable def a055080 (n k : ℕ) : ℕ :=
  (Set.range (fun F : MinimalCover n k => {G | CoverIso F G})).ncard

theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ n - 1 → T n k = a055080 n k := by
  sorry

end OMA.S_oeis_a347699
