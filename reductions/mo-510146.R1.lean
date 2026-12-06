import OMAStatements.S_mo_510146

-- Reduction mo-510146.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_510146_R1

open OMA.S_mo_510146

def H1 : Prop := (∀ θ φ ψ t : ℝ,
    (euler θ φ (ψ+t) = euler θ φ ψ ↔ ∃ k : ℤ, t = k*(4*π)) ∧
    euler θ φ (ψ+2*π) = -(euler θ φ ψ))

def H2 : Prop := (∀ u ψ t : ℝ, 0 < u → ((u/2 : ℝ) * phase (ψ+t) = (u/2 : ℝ) * phase ψ ↔ ∃ k : ℤ, t = k*(2*π)))

def H3 : Prop := (∀ u ψ du dψ : ℝ,
    (du*cos ψ/2-u*sin ψ*dψ/2)^2 + (du*sin ψ/2+u*cos ψ*dψ/2)^2 = (du^2+u^2*dψ^2)/4)

def H4 : Prop := (∀ p q : ℂ × ℂ, invMap p = invMap q ↔ p=q ∨ p= -q)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_510146.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_510146_R1
