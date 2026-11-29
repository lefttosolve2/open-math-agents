import Mathlib

/-!
# Two forms of a q-hypergeometric series (MathOverflow 143904)

The question displays the series
`∑_{n≥0} (-1)^n z^n q^{C(n,2)} / (q^2;q^2)_n`
and states that it equals `∑_{n≥0} (-1)^n z^n q^{C(n,2)} / ((q;q)_n (-q;q)_n)`
(here `(a;q)_n = ∏_{k=0}^{n-1} (1 - a q^k)`), and then asks for a closed form of the series.

Formalized here: only the stated equality of these two series, as complex `tsum`s for every
complex `q` and `z`, with the q-Pochhammer symbols written as explicit finite products
`(q^2;q^2)_n = ∏_{k=1}^n (1 - q^{2k})`, `(q;q)_n = ∏_{k=1}^n (1 - q^k)` and
`(-q;q)_n = ∏_{k=1}^n (1 + q^k)`. The first equality in the question's displayed chain
(the form with exponentials) and the closed form that is asked for are NOT formalized.

Source: https://mathoverflow.net/questions/143904

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_143904

theorem main : ∀ q z : ℂ,
    (∑' n : ℕ, (-1 : ℂ) ^ n *
        (z ^ n / ∏ k ∈ Finset.Icc 1 n, (1 - q ^ (2 * k))) * q ^ (n.choose 2)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n *
        (z ^ n / ((∏ k ∈ Finset.Icc 1 n, (1 - q ^ k)) * ∏ k ∈ Finset.Icc 1 n, (1 + q ^ k))) *
          q ^ (n.choose 2) := by sorry

end OMA.S_mo_143904
