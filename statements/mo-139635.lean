import Mathlib

/-!
# MathOverflow mo-139635: unitary transformation of a diagonal matrix to a polynomial in the shift

Source: https://mathoverflow.net/questions/139635
-- Credit: @max-otc

Claim (the asker's question, which the answers and comments challenge): for every dimension `n`
and every diagonal matrix `M = diag(m_1, ..., m_n)` with all `m_i ≥ 0`, there exist unitary
`U, V ∈ U(n)` and complex numbers `c_0, ..., c_{n-1}` such that
`U M V = ∑_{k=0}^{n-1} c_k S^k`, where `S` is the nilpotent upper shift matrix with ones on the
superdiagonal and zeros elsewhere.

Conventions: matrices are indexed by `Fin n` over `ℂ`; `S i j = 1` iff `j = i + 1`;
`U(n)` is `Matrix.unitaryGroup (Fin n) ℂ`; the `c_k` are arbitrary complex numbers.
-/

namespace OMA.S_mo_139635

/-- The `n × n` upper shift matrix: ones on the superdiagonal, zeros elsewhere. -/
def S (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

theorem main :
    ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 ≤ m i) →
      ∃ U V : Matrix.unitaryGroup (Fin n) ℂ, ∃ c : Fin n → ℂ,
        (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (m i : ℂ))
            * (V : Matrix (Fin n) (Fin n) ℂ)
          = ∑ k : Fin n, c k • (S n) ^ (k : ℕ) := by
  sorry

end OMA.S_mo_139635
