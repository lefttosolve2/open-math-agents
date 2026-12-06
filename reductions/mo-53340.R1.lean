import OMAStatements.S_mo_53340

-- Reduction mo-53340.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_53340_R1

open OMA.S_mo_53340

def H1 : Prop := ∀ (n : ℕ), 0 < n → ∀ (N u v : ℝ → E n) (f : ℝ → ℂ),
    ContDiff ℝ ∞ N → (∀ t, ⟪N t,N t⟫_ℂ = 1) → ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ContDiff ℝ ∞ f →
    (∀ t, ⟪N t,u t⟫_ℂ = 0) → (∀ t, ⟪N t,v t⟫_ℂ = 0) →
    ∀ t, ⟪N t,D N u t⟫_ℂ = 0

def H2 : Prop := ∀ (n : ℕ), D N (fun s => u s + v s) t = D N u t + D N v t

def H3 : Prop := ∀ (n : ℕ), D N (fun s => f s • u s) t = deriv f t • u t + f t • D N u t

def H4 : Prop := ∀ (n : ℕ), deriv (fun s => ⟪u s,v s⟫_ℂ) t = ⟪D N u t,v t⟫_ℂ + ⟪u t,D N v t⟫_ℂ

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_53340.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_53340_R1
