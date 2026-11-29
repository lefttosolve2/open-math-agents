import Mathlib

/-!
# An explicit double-sum formula for the even Euler numbers

Source: https://mathoverflow.net/questions/442379
Credit: @marcusbuffett

Question (MathOverflow 442379, 2023). The Euler numbers `E_n` are defined by
`sech x = ∑ E_n xⁿ / n!`. The asker quotes the explicit formula (NIST DLMF 24.6.4)
`E_{2n} = ∑_{k=1}^{n} (-1)^k / 2^{k-1} ∑_{m=0}^{k-1} (-1)^m C(2k, m) (k - m)^{2n}`
and asks for a proof.

`main` states the formula for every `n ≥ 1` (for `n = 0` the right-hand side is the empty sum,
while `E_0 = 1`).

Conventions:
* Power series are formal, over `ℚ`. `cosh x` is `(eˣ + e⁻ˣ)/2`, i.e.
  `C (1/2) * (exp ℚ + rescale (-1) (exp ℚ))`, and `sech x` is its inverse `coshS⁻¹` in `ℚ⟦X⟧`
  (the constant coefficient of `cosh` is `1`).
* `E_{2n} = (2n)! · [x^{2n}] sech x`, so the statement reads
  `(2n)! * coeff (2n) coshS⁻¹ = ∑_{k ∈ [1, n]} (-1)^k / 2^(k-1) * ∑_{m < k} (-1)^m C(2k, m) (k - m)^(2n)`.
-/

open PowerSeries

namespace OMA.S_mo_442379

/-- `cosh x = (eˣ + e⁻ˣ)/2` as a formal power series over `ℚ`. -/
noncomputable def coshS : ℚ⟦X⟧ := C (1 / 2 : ℚ) * (exp ℚ + rescale (-1 : ℚ) (exp ℚ))

/-- For `n ≥ 1`, `E_{2n} = ∑_{k=1}^{n} (-1)^k / 2^{k-1} ∑_{m=0}^{k-1} (-1)^m C(2k, m) (k - m)^{2n}`,
where `E_{2n} = (2n)! [x^{2n}] sech x`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((2 * n).factorial : ℚ) * coeff (2 * n) coshS⁻¹ =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k / 2 ^ (k - 1) *
        ∑ m ∈ Finset.range k, (-1 : ℚ) ^ m * ((2 * k).choose m : ℚ) *
          ((k - m : ℕ) : ℚ) ^ (2 * n) := by
  sorry

end OMA.S_mo_442379
