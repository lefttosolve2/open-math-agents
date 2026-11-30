import Mathlib

/-!
# Making Hermitian matrices almost commute

Source: https://mathoverflow.net/questions/410423 (permanganate, 9 December 2021).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Consider two Hermitian matrices `A, B ∈ ℂ^{n × n}`. I'm interested in finding another
> Hermitian matrix `A'` that is close to `A` and almost commutes with `B`. More precisely, I'd
> like to have bounds on the errors `‖A-A'‖` and `‖[A',B]‖` that can be achieved (where `‖.‖`
> is the trace norm for instance).
>
> I know this paper (https://arxiv.org/abs/0808.2474) where, if `B` can also be replaced with a
> close matrix `B'`, then a bound is given on `‖A-A'‖` and `‖B-B'‖` under the condition that
> `[A',B'] = 0`. In my case, the matrix `B` cannot be modified and I don't require `[A',B] = 0`
> exactly.

This file states the exact trade-off between the two errors, for the Frobenius norm.

Reading choices (for the reviewer):

* The norm. The asker leaves it open ('the trace norm for instance'); we use the Frobenius
  (Hilbert-Schmidt) norm, as in the answer by Federico Poloni. `frob M` is the SQUARED Frobenius
  norm `∑ᵢ ∑ⱼ ‖Mᵢⱼ‖²`, written out entrywise.
* 'Bounds on the errors that can be achieved' is read as the exact Pareto frontier of the
  achievable pairs `(‖A' - A‖², ‖[A', B]‖²)` over Hermitian `A'`, in scalarized form: for every
  weight `α > 0`, the least value of `α ‖A' - A‖² + ‖A' B - B A'‖²` is computed in closed form
  (`IsLeast`: it is a lower bound for every Hermitian `A'` and it is attained). The achievable
  set is convex (the objective is a convex quadratic on the real vector space of Hermitian
  matrices), so these weighted minima describe its whole lower-left frontier.
* `B` is given through a unitary diagonalization `B = U diag(b) U*` with real eigenvalues `b`
  (every Hermitian `B` has one, by the spectral theorem). The statement quantifies over EVERY
  such diagonalization rather than using Mathlib's chosen eigenbasis, so it does not depend on
  that choice; the hypothesis `B.IsHermitian` is kept for fidelity although it follows.
* The answer is expressed through the entries of `A` in the eigenbasis of `B`,
  `Ã = U* A U`, and the eigenvalue gaps `bᵢ - bⱼ`:
  `min = ∑ᵢ ∑ⱼ α (bᵢ - bⱼ)² / (α + (bᵢ - bⱼ)²) · ‖Ãᵢⱼ‖²`.
* Not formalized: other norms (trace norm, operator norm), and the paper's setting where `B` may
  also be changed.
-/

namespace OMA.S_mo_410423

open Matrix

/-- The squared Frobenius norm `∑ᵢ ∑ⱼ ‖Mᵢⱼ‖²` of a complex square matrix. -/
noncomputable def frob {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖M i j‖ ^ 2

/-- The exact weighted trade-off between `‖A' - A‖²` and `‖[A', B]‖²` (Frobenius norm) over
Hermitian `A'`: for every weight `α > 0`, the least value of
`α ‖A' - A‖² + ‖A' B - B A'‖²` is `∑ᵢ ∑ⱼ α (bᵢ - bⱼ)² / (α + (bᵢ - bⱼ)²) · ‖(U* A U)ᵢⱼ‖²`,
where `B = U diag(b) U*` is any unitary diagonalization of `B`. -/
theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian → B.IsHermitian →
    ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ b : Fin n → ℝ,
    B = U * diagonal (fun i => (b i : ℂ)) * star U →
    ∀ α : ℝ, 0 < α →
    IsLeast {r : ℝ | ∃ A' : Matrix (Fin n) (Fin n) ℂ, A'.IsHermitian ∧
        r = α * frob (A' - A) + frob (A' * B - B * A')}
      (∑ i, ∑ j, α * (b i - b j) ^ 2 / (α + (b i - b j) ^ 2) * ‖(star U * A * U) i j‖ ^ 2) := by
  sorry

end OMA.S_mo_410423
