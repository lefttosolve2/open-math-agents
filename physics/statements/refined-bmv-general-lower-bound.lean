import Mathlib

/-!
Formal statement of the physics problem refined-bmv-general-lower-bound:
General Lower Bound of the Refined Bessis–Moussa–Villani Conjecture
https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim: for all positive integers `d, n, m` and all Hermitian `H, K ∈ M_d(ℂ)`, with `A = e^H`, `B = e^K`,

    𝒜_{n,m}(A, B) = (1 / C(n+m, n)) Σ_{W} Re Tr(W)  ≥  Tr(e^{nH + mK}),

the sum running over the distinct orderings of `n` copies of `A` and `m` copies of `B`. This concerns the
lower bound of the refined BMV conjecture only (the upper bound is disproved elsewhere).
-/

namespace OMA.Physics.refined_bmv_general_lower_bound

open scoped BigOperators Matrix
open Complex

/-- Operators on `ℂ^d`. -/
abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- `M` is Hermitian. -/
def IsHermitian {d : ℕ} (M : Op d) : Prop := M.IsHermitian

/-- The matrix exponential `e^M`. -/
noncomputable def mexp {d : ℕ} (M : Op d) : Op d := NormedSpace.exp M

/-- The matrix of the word that places `A` at the positions in `S` and `B` elsewhere.
The product is taken left to right in the order of `Fin (n+m)`. -/
noncomputable def wordMatrix {d n m : ℕ} (A B : Op d) (S : Finset (Fin (n + m))) : Op d :=
  (List.ofFn (fun i : Fin (n + m) => if i ∈ S then A else B)).prod

/-- The averaged quantity `𝒜_{n,m}(A,B)`. -/
noncomputable def Amat {d n m : ℕ} (A B : Op d) : ℝ :=
  (1 / (Nat.choose (n + m) n : ℝ)) *
    ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin (n + m)) => S.card = n),
      (wordMatrix A B S).trace.re

/-- **The problem.** For every dimension, every pair of nonnegative integers and every pair of Hermitian
matrices, the BMV average is at least `Tr(e^{nH + mK})`. -/
theorem main :
    ∀ (d n m : ℕ) (_ : 0 < d) (_ : 0 < n) (_ : 0 < m)
      (H K : Op d), IsHermitian H → IsHermitian K →
      Amat (d := d) (n := n) (m := m) (mexp H) (mexp K) ≥
        (mexp (d := d) ((n : ℂ) • H + (m : ℂ) • K)).trace.re := by
  sorry

end OMA.Physics.refined_bmv_general_lower_bound
