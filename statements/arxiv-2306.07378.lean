import Mathlib

/-!
# Finite-pole geometric Lax coordinates

Olivier Marchal and Mohamad Alameddine, *Isomonodromic and isospectral
deformations of meromorphic connections: the sl₂(ℂ) case*, equation (4-28).
https://arxiv.org/abs/2306.07378

At each finite pole, the scalar change of coordinates (4-24) is a lower
triangular Toeplitz matrix times the momentum vector, with two explicit
correction terms. The rows enumerate the R and Q entries in descending order.
-/

namespace OMA.S_arxiv_2306_07378

open scoped BigOperators Matrix

def poleMatrix (r : ℕ) (Q : ℕ → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => if j.val ≤ i.val then Q (r - i.val + j.val) else 0

theorem main : ∀ (r : ℕ) (Q P : ℕ → ℂ) (g₀ t X ω : ℂ) (_hω : ω ≠ 0),
    (fun i : Fin r =>
      (∑ m ∈ Finset.range (i.val + 1), P (m + 1) * Q (r - i.val + m)) -
        (g₀ + t * X) / ω * Q (r - i.val) -
        t / ω * (if i.val = 0 then 0 else Q (r - i.val + 1))) =
    (fun i : Fin r =>
      (poleMatrix r Q *ᵥ fun j => P (j.val + 1)) i -
        (g₀ + t * X) / ω * Q (r - i.val) -
        t / ω * (if i.val = 0 then 0 else Q (r - i.val + 1))) := by
  sorry

end OMA.S_arxiv_2306_07378
