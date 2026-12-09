import OMAStatements.S_mo_478504

namespace OMA.R_mo_478504_R1

open OMA.S_mo_478504 Set

/-- Analytic continuation for the one-dimensional Cartan domain. -/
def H1 : Prop := ∀ φ : (Fin 1 → ℂ) → (Fin 1 → ℂ),
  IsBiholomorphicAutomorphism (cartanDomain 1) φ →
  ∃ (U : Set (Fin 1 → ℂ)) (F : (Fin 1 → ℂ) → (Fin 1 → ℂ)),
    IsOpen U ∧ closure (cartanDomain 1) ⊆ U ∧
      AnalyticOnNhd ℂ F U ∧ Set.EqOn F φ (cartanDomain 1)

/-- The higher-dimensional continuation problem. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ φ : (Fin n → ℂ) → (Fin n → ℂ),
  IsBiholomorphicAutomorphism (cartanDomain n) φ →
  ∃ (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → (Fin n → ℂ)),
    IsOpen U ∧ closure (cartanDomain n) ⊆ U ∧
      AnalyticOnNhd ℂ F U ∧ Set.EqOn F φ (cartanDomain n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_478504.main := by
  intro disk general n hn φ hφ
  by_cases h : n = 1
  · subst n
    exact disk φ hφ
  · exact general n (by omega) φ hφ

end OMA.R_mo_478504_R1
