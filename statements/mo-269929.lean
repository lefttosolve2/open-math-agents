import Mathlib

/-!
# Independence of elements of a finite field over a subfield

Source: https://mathoverflow.net/questions/269929

Let `F` be a finite field with `q` elements and `L ⊇ F` a finite field with `q ^ n` elements.
For `a_1, …, a_k ∈ L` with `n ≥ k`, the Moore determinant with columns `a_i, a_i^q, …` vanishes
if and only if the `a_i` are linearly dependent over `F`. The question asks whether, for distinct
exponents `h_1, …, h_{k-1}`, the determinant of the matrix with columns
`a_i, a_i^{q^{h_1}}, …, a_i^{q^{h_{k-1}}}` vanishes if and only if the `a_i` are linearly
dependent over the subfield `F_{q^m}` of `L`, where `m = gcd(h_1, …, h_{k-1}, n)`.

We index the columns by `j : Fin k` with exponents `h j`, where `h 0 = 0` gives the first
column `a_i` and `h` is injective (the `h_j` are distinct and nonzero for `j ≠ 0`). The subfield
`F_{q^m}` of `L` is `{x ∈ L | x ^ (q ^ m) = x}`, so linear dependence over it means a nonzero
coefficient vector with entries in that set.
-/

namespace OMA.S_mo_269929

theorem main :
    ∀ (F L : Type) [Field F] [Fintype F] [Field L] [Fintype L] [Algebra F L]
      (n k : ℕ) (h : Fin k → ℕ) (a : Fin k → L),
      Module.finrank F L = n → k ≤ n → Function.Injective h →
      (∀ j : Fin k, (j : ℕ) = 0 → h j = 0) →
      ((Matrix.of fun i j : Fin k => a i ^ (Fintype.card F ^ h j)).det = 0 ↔
        ∃ c : Fin k → L, c ≠ 0 ∧
          (∀ i, c i ^ (Fintype.card F ^ Nat.gcd (Finset.univ.gcd h) n) = c i) ∧
          ∑ i, c i * a i = 0) := by
  sorry

end OMA.S_mo_269929
