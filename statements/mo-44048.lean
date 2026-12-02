import Mathlib

/-!
# Closed walks on the triangular lattice and `∑ binom(n, j)^3`

Source: https://mathoverflow.net/questions/44048

Question (MathOverflow 44048). On the hexagonal lattice in the asker's sense (the equilateral
triangular lattice, each point having six neighbours), let `W_n` be the number of walks of length
`n` that start and end at a fixed point, with no other constraint. The asker found the identity
`∑_{j=0}^{n} binom(n, j)^3 = ∑_{j=0}^{n} binom(n, j) 2^j W_{n-j}` (with `W_0 = 1`, `W_1 = 0`),
and asks about it and about a `q`-deformation.

`main` states the identity for every `n`.

Translation choices: the triangular lattice is `ℤ × ℤ` with the six steps `(1,0)`, `(0,1)`,
`(-1,1)`, `(-1,0)`, `(0,-1)`, `(1,-1)`; a walk of length `n` is a sequence of `n` steps, and `W n`
counts those whose steps sum to `0`.
-/

namespace OMA.S_mo_44048

/-- The six unit steps of the triangular lattice. -/
def step : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- `W n`: closed walks of length `n` on the triangular lattice. -/
def W (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 6 => ∑ i, step (w i) = 0)).card

/-- The asker's identity `∑ binom(n, j)^3 = ∑ binom(n, j) 2^j W_{n-j}`. -/
theorem main : ∀ n : ℕ,
    ∑ j ∈ Finset.range (n + 1), n.choose j ^ 3 =
      ∑ j ∈ Finset.range (n + 1), n.choose j * 2 ^ j * W (n - j) := by
  sorry

end OMA.S_mo_44048
