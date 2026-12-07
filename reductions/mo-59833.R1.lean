import OMAStatements.S_mo_59833

-- Reduction mo-59833.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_59833_R1

open OMA.S_mo_59833

def H1 : Prop := (∀ (ℓ : ℕ) (h : (Fin ℓ →₀ ℕ) → ℕ) (D : Finset (Fin ℓ →₀ ℕ)) (n : Fin ℓ →₀ ℕ),
      MvPolynomial.coeff n (trunc h D) = if n ∈ D then (h n : ℂ) else 0)

def H2 : Prop := (∀ (ℓ : ℕ) (h : (Fin ℓ →₀ ℕ) → ℕ),
      (∃ D₀ : Finset (Fin ℓ →₀ ℕ), ∀ D, D₀ ⊆ D → trunc h D = trunc h D₀) ↔
      Set.Finite {n | h n ≠ 0})

def H3 : Prop := (∃ h : ℕ → ℕ, ¬ ∃ p q : Polynomial ℂ, q.coeff 0 ≠ 0 ∧
      (q : PowerSeries ℂ) * PowerSeries.mk (fun n => (h n : ℂ)) = (p : PowerSeries ℂ))

def H4 : Prop := (∀ (ℓ : ℕ) (W : (Fin ℓ →₀ ℕ) → Type)
      [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
      [∀ n, FiniteDimensional ℂ (W n)] (U : ∀ n, Submodule ℂ (W n)),
      (∀ n, Module.finrank ℂ (U n) ≤ Module.finrank ℂ (W n)) ∧
      (∀ n, Module.finrank ℂ (W n) = Module.finrank ℂ (U n) + Module.finrank ℂ (W n ⧸ U n)) ∧
      (∀ D, trunc (fun n => Module.finrank ℂ (W n)) D =
        trunc (fun n => Module.finrank ℂ (U n)) D + trunc (fun n => Module.finrank ℂ (W n ⧸ U n)) D))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_59833.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_59833_R1
