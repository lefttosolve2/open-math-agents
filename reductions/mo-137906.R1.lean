import OMAStatements.S_mo_137906

-- Reduction mo-137906.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_137906_R1

open OMA.S_mo_137906

def H1 : Prop := ∀ (T : H →L[ℂ] H) (w : ℕ → ℂ) (h₀ : ∀ x, T x 0 = 0) (hs : ∀ x n, T x (n+1) = w n*x n) (k : ℕ) (hk : 0 < k), IsClosed ((tail k : Submodule ℂ H) : Set H)

def H2 : Prop := ∀ (T : H →L[ℂ] H) (w : ℕ → ℂ) (h₀ : ∀ x, T x 0 = 0) (hs : ∀ x n, T x (n+1) = w n*x n) (k : ℕ) (hk : 0 < k), tail k ≠ ⊥

def H3 : Prop := ∀ (T : H →L[ℂ] H) (w : ℕ → ℂ) (h₀ : ∀ x, T x 0 = 0) (hs : ∀ x n, T x (n+1) = w n*x n) (k : ℕ) (hk : 0 < k), tail k ≠ ⊤

def H4 : Prop := ∀ (T : H →L[ℂ] H) (w : ℕ → ℂ) (h₀ : ∀ x, T x 0 = 0) (hs : ∀ x n, T x (n+1) = w n*x n) (k : ℕ) (hk : 0 < k), ∀ x ∈ tail k, T x ∈ tail k

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_137906.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_137906_R1
