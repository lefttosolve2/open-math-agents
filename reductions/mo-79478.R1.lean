import OMAStatements.S_mo_79478

-- Reduction mo-79478.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_79478_R1

open OMA.S_mo_79478

def H1 : Prop := ∀ (Ω : Type) (n : ℕ) (β : ℝ) (H : Fin n → ℝ)
      (q : ℝ) (_ : 0 < q) (X U : ℕ → Ω → ℝ)
      (V : ℕ → Ω → Fin n → ℝ)
      (_ : ∀ t ω, X (t+1) ω = β * X t ω + U t ω)
      (c : ℝ) (_ : c ≠ 0), (∀ t ω, c * X (t+1) ω = β * (c * X t ω) + c * U t ω)

def H2 : Prop := ∀ (Ω : Type) (n : ℕ) (β : ℝ) (H : Fin n → ℝ)
      (q : ℝ) (_ : 0 < q) (X U : ℕ → Ω → ℝ)
      (V : ℕ → Ω → Fin n → ℝ)
      (_ : ∀ t ω, X (t+1) ω = β * X t ω + U t ω)
      (c : ℝ) (_ : c ≠ 0), (∀ t ω i, (H i / c) * (c * X t ω) + V t ω i = H i * X t ω + V t ω i)

def H3 : Prop := ∀ (Ω : Type) (n : ℕ) (β : ℝ) (H : Fin n → ℝ)
      (q : ℝ) (_ : 0 < q) (X U : ℕ → Ω → ℝ)
      (V : ℕ → Ω → Fin n → ℝ)
      (_ : ∀ t ω, X (t+1) ω = β * X t ω + U t ω)
      (c : ℝ) (_ : c ≠ 0), 0 < c^2 * q

def H4 : Prop := ∀ (Ω : Type) (n : ℕ) (β : ℝ) (H : Fin n → ℝ)
      (q : ℝ) (_ : 0 < q) (X U : ℕ → Ω → ℝ)
      (V : ℕ → Ω → Fin n → ℝ)
      (_ : ∀ t ω, X (t+1) ω = β * X t ω + U t ω)
      (c : ℝ) (_ : c ≠ 0), (c^2 ≠ 1 → c^2 * q ≠ q)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_79478.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_79478_R1
