import OMAStatements.S_mo_257610

-- Reduction mo-257610.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_257610_R1

open OMA.S_mo_257610

def H1 : Prop := ∀ (l : ℕ) (_ : 0 < l), (Function.Bijective (fun v : Fin l → ℂ => (MvPolynomial.aeval v : R l →ₐ[ℂ] ℂ)))

def H2 : Prop := ∀ (l : ℕ) (_ : 0 < l), (∀ (v : Fin l → ℂ) (i : Fin l), MvPolynomial.aeval v (MvPolynomial.X i : R l) = v i)

def H3 : Prop := ∀ (l : ℕ) (_ : 0 < l), (∀ (M : Type) [AddCommGroup M] [Module (R l) M], Set.BijOn (@point l)
      {v | Nontrivial (LocalizedModule (point v).asIdeal.primeCompl M)}
      {p | p ∈ Module.support (R l) M ∧ IsClosed ({p} : Set (PrimeSpectrum (R l)))})

def H4 : Prop := ∀ (l : ℕ) (_ : 0 < l), (∃ p ∈ Module.support (R l) (R l), ∀ v : Fin l → ℂ, p ≠ point v)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_257610.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_257610_R1
