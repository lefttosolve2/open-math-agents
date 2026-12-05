import FormalConjectures.ErdosProblems.«114»
import Mathlib

/-!
# Translation-normalized centered polynomial reduction for Erdős Problem 114

Reduces the Erdős–Herzog–Piranian lemniscate length conjecture
(`lemniscateLength p ≤ lemniscateLength (X^n - 1)` for all monic degree-`n` `p : ℂ[X]`, `n ≥ 1`)
to centered polynomials (`q.coeff (n - 1) = 0`, i.e., root centroid at `0`) of degree `n ≥ 2`:
- `H1`: Translation invariance of `lemniscateLength`, Tschirnhaus centering
  (`q = p.comp (X + C (-p.coeff (n - 1) / n))` is monic of degree `n` with `q.coeff (n - 1) = 0`
  and `lemniscateLength q = lemniscateLength p`), and exact resolution of degree `n = 1`.
  (Provable via 1-Lipschitz translation invariance of Hausdorff measure `μH[1]` and binomial expansion.)
- `H2`: Open centered-polynomial core for degrees `n ≥ 2`.
-/

namespace OMA.R_Erdos114_erdos_114_R3

open Polynomial Erdos114

/-- Translation invariance, Tschirnhaus centering `q.coeff (n - 1) = 0`, and degree-1 resolution (provable). -/
def H1 : Prop :=
  (∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ q.coeff (n - 1) = 0 ∧
      lemniscateLength q = lemniscateLength p) ∧
  (∀ p : ℂ[X], p.Monic → p.natDegree = 1 →
    lemniscateLength p = lemniscateLength (X ^ 1 - 1))

/-- Open centered-polynomial core for degrees `n ≥ 2`: every monic degree-`n` polynomial
with zero sub-leading coefficient (`q.coeff (n - 1) = 0`) has `lemniscateLength q ≤ lemniscateLength (X^n - 1)`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
    lemniscateLength q ≤ lemniscateLength (X ^ n - 1)

theorem main : H1 → H2 → type_of% @Erdos114.erdos_114 := by
  intro h1 h2 n hn p hp hdeg
  obtain ⟨hcenter, hdeg1⟩ := h1
  by_cases hn1 : n = 1
  · subst hn1
    exact (hdeg1 p hp hdeg).le
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨q, hq_monic, hq_deg, hq_zero, hq_len⟩ := hcenter n p hn hp hdeg
    rw [← hq_len]
    exact h2 n hn2 q hq_monic hq_deg hq_zero

end OMA.R_Erdos114_erdos_114_R3
