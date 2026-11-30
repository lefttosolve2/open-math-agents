import Mathlib

namespace OMA.S_arxiv_2006_10209

abbrev FiniteMatroid (n : ℕ) := Matroid (Fin n)

noncomputable def rankNat {n : ℕ} (M : FiniteMatroid n) : ℕ := M.eRank.toNat

noncomputable def flats {n : ℕ} (M : FiniteMatroid n) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n)).powerset.filter (fun F => M.IsFlat (F : Set (Fin n)))

/-- Characteristic polynomial χ_M(t) = Σ_{A ⊆ E} (-1)^|A| t^(r - r(A)). -/
noncomputable def characteristic {n : ℕ} (M : FiniteMatroid n) : Polynomial ℤ := by
  classical
  exact ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun A : Finset (Fin n) => (A : Set (Fin n)) ⊆ M.E),
    (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ (rankNat M - (M.eRk (A : Set (Fin n))).toNat)

/-- Polynomial reversal at the specified rank. -/
noncomputable def reverseAt (r : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (r + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ (r - j)

/-- Sparse paving of rank r = rankNat M: every circuit has at least r elements, and
any two distinct circuits of size r meet in at most r - 2 elements. -/
noncomputable def IsSparsePaving {n : ℕ} (M : FiniteMatroid n) : Prop :=
  ∀ C : Set (Fin n), M.IsCircuit C → rankNat M ≤ C.ncard ∧
    ∀ D : Set (Fin n), M.IsCircuit D → C ≠ D →
      C.ncard = rankNat M → D.ncard = rankNat M → (C ∩ D).ncard + 2 ≤ rankNat M

/-- Kazhdan–Lusztig family of matroids: for each loopless M of rank r,
P_M = 1 when r = 0, deg P_M < r/2 when r > 0, and
t^r P_M(t⁻¹) = Σ_{F flat} χ_{M|F}(t) · P_{M/F}(t). -/
def IsKLFamily {n : ℕ} (P : FiniteMatroid n → Polynomial ℤ) : Prop :=
  ∀ M : FiniteMatroid n, M.Loopless →
    (rankNat M = 0 → P M = 1) ∧
    (0 < rankNat M → 2 * (P M).natDegree < rankNat M) ∧
    reverseAt (rankNat M) (P M) =
      ∑ F ∈ flats M,
        characteristic (M.restrict (F : Set (Fin n))) *
          P (M.contract (F : Set (Fin n)))

/--
Positivity of Kazhdan–Lusztig polynomials for sparse paving matroids.
Source: arXiv:2006.10209, "A Combinatorial Formula for Kazhdan-Lusztig Polynomials
of Sparse Paving Matroids" (https://arxiv.org/abs/2006.10209).

The statement asserts that the Kazhdan–Lusztig polynomial of every loopless
sparse paving matroid has nonnegative coefficients. The family P is the
unique Kazhdan–Lusztig family, so the existential is equivalent to the
claim about the actual polynomials.
-/
theorem main : ∀ n : ℕ, ∃ P : FiniteMatroid n → Polynomial ℤ, IsKLFamily P ∧
    ∀ M : FiniteMatroid n, M.Loopless → IsSparsePaving M →
      ∀ i : ℕ, 0 ≤ (P M).coeff i :=
  by sorry

end OMA.S_arxiv_2006_10209
