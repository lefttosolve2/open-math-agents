import OMAStatements.S_mo_168813

-- Reduction mo-168813.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_168813_R1

open OMA.S_mo_168813

def H1 : Prop := (∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      ∃ k₀ : Fin n,
        lapEigenvalues G k₀ = 0 ∧
        (∀ k : Fin n, k ≠ k₀ → 0 < lapEigenvalues G k) ∧
        (∀ u w : Fin n,
          ∑ k ∈ Finset.univ.erase k₀,
            (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k ≤
              (G.dist u w : ℝ)) ∧
        (∀ u w : Fin n,
          ∑ k ∈ Finset.univ.erase k₀,
            (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k ≤
              (diam G : ℝ)))

def H2 : Prop := (∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      0 < algConn G ∧
      moharMcKayBound G ≤ (diam G : ℝ) ∧
      ⌈moharMcKayBound G⌉₊ ≤ diam G)

def H3 : Prop := (∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      kirchhoffBound G ≤ (diam G : ℝ) ∧
      ⌈kirchhoffBound G⌉₊ ≤ diam G)

def H4 : Prop := (∀ {n : ℕ}, 3 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      (∃ k₁ k₂ : Fin n, k₁ ≠ k₂ ∧
        lapEigenvalues G k₁ = algConn G ∧ lapEigenvalues G k₂ = algConn G) →
      moharMcKayBound G < kirchhoffBound G) ∧ (∀ {n : ℕ}, 3 ≤ n →
      algConn (⊤ : SimpleGraph (Fin n)) = (n : ℝ) ∧
      moharMcKayBound (⊤ : SimpleGraph (Fin n)) = 4 / (n : ℝ) ^ 2 ∧
      kirchhoffBound (⊤ : SimpleGraph (Fin n)) = 2 / (n : ℝ) ∧
      moharMcKayBound (⊤ : SimpleGraph (Fin n)) < kirchhoffBound (⊤ : SimpleGraph (Fin n)) ∧
      kirchhoffBound (⊤ : SimpleGraph (Fin n)) / moharMcKayBound (⊤ : SimpleGraph (Fin n)) =
        (n : ℝ) / 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_168813.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_168813_R1
