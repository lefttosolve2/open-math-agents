import OMAStatements.S_mo_369378

-- Reduction mo-369378.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_369378_R1

open OMA.S_mo_369378

def H1 : Prop := (∀ u : ℝ, 0 < u → 1/(1-Real.exp (-u)) - 1/(Real.exp u-1) = 1)

def H2 : Prop := (∀ (m : ℕ) (b : Fin m → ℂ) (d : Fin m → ℕ) (a : Fin m → ℝ),
      (∀ ε > 0, IntegrableOn (axisKernel (expPolynomial b d a) ε) (Ioi (0:ℝ))) ∧
      Tendsto (fun R => (∫ t in (0:ℝ)..R, expPolynomial b d a (t:ℂ)) -
        ∑ j, b j * cutoffPart (d j) (a j) R) atTop (𝓝 (∑ j, b j * regularValue (d j) (a j))) ∧
      Tendsto (fun ε => axisAbel (expPolynomial b d a) ε -
        ∑ j, b j * abelPart (d j) (a j) ε) (𝓝[>] 0) (𝓝 (∑ j, b j * regularValue (d j) (a j))) ∧
      ((∀ j, a j < 0) → IntegrableOn (fun t : ℝ => expPolynomial b d a (t:ℂ)) (Ioi (0:ℝ)) ∧
        (∫ t in Ioi (0:ℝ), expPolynomial b d a (t:ℂ)) = ∑ j, b j * regularValue (d j) (a j)))

def H3 : Prop := Tendsto (axisAbel (term 0 1)) (𝓝[>] 0) (𝓝 (-1))

def H4 : Prop := (∀ ε > 0, axisAbel (term 1 0) ε = -((ε:ℂ)^2)⁻¹)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_369378.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_369378_R1
