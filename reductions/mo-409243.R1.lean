import OMAStatements.S_mo_409243

-- Reduction mo-409243.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_409243_R1

open OMA.S_mo_409243

def H1 : Prop := (let A := Finset.univ.filter (binaryGood 0)
     let B := Finset.univ.filter (binaryGood 1)
     fair A=13/16 ∧ fair B=13/16 ∧ fair (A∩B)=11/16 ∧ fair A*fair B < fair (A∩B))

def H2 : Prop := (let E := (Finset.univ : Finset (Bits × Bool)).filter (fun p => p.2=binaryHeight p.1)
     let A := E.filter (fun p => p.1 0 0 ≤ p.2)
     let B := E.filter (fun p => p.1 1 0 ≤ p.2)
     fair E=1/2 ∧ (fair A/fair E)*(fair B/fair E) < fair (A∩B)/fair E)

def H3 : Prop := (∀ s, (law s).real (leftEvent s)ᶜ = ∫ x in (0:ℝ)..1, x*(1-(1-x)^2)^(s+1))

def H4 : Prop := (∀ s, (law s).real ((leftEvent s)ᶜ ∩ (rightEvent s)ᶜ) =
      2*∫ x in (0:ℝ)..1,(1-x)*x^2*(1-(1-x)^2)^s) ∧ (let μ := law 2
     let A := leftEvent 2
     let B := rightEvent 2
     μ.real A=187/280 ∧ μ.real B=187/280 ∧ μ.real (A∩B)=47/105 ∧
       μ.real A*μ.real B < μ.real (A∩B))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_409243.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_409243_R1
