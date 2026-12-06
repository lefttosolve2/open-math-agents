import OMAStatements.S_mo_441982

-- Reduction mo-441982.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_441982_R1

open OMA.S_mo_441982

def H1 : Prop := (∀ d j : ℕ, coeff d j = if j ≤ d then (2*d).choose (d-j) else 0)

def H2 : Prop := (∀ d j : ℕ, 0 < j → coeff d j < coeff d 0)

def H3 : Prop := (∀ d : ℕ, arrangementMean d = (d : ℝ)*d.centralBinom / (4^d + (d.centralBinom : ℝ)))

def H4 : Prop := Tendsto arrangementMean atTop atTop ∧ Tendsto (fun d : ℕ => arrangementMean d / Real.sqrt ((d : ℝ)/Real.pi)) atTop (𝓝 1) ∧ ∀ (P : ℤ[X]), P ≠ 0 → ∀ m ≤ P.natDegree,
      (∀ i < m, coeffLaw P i ≤ coeffLaw P (i+1)) →
      (∀ i, m ≤ i → i < P.natDegree → coeffLaw P (i+1) ≤ coeffLaw P i) →
      let D

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_441982.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_441982_R1
