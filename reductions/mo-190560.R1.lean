import OMAStatements.S_mo_190560

-- Reduction mo-190560.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_190560_R1

open OMA.S_mo_190560

def H1 : Prop := ∀ (a σ : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)), 0 < a → 0 < σ →
      (∀ q ∈ p :: ps, σ < q.1 ∧ 0 < q.2) →
      (∀ s : ℝ, -σ ≤ s →
        IntegrableOn (fun x => Real.exp (-s * x) * logDensity p ps x) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * logDensity p ps x) = gammaProduct s p ps)

def H2 : Prop := ∀ (a σ : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)), IntegrableOn (fun x => Real.log (1+a*x) * logDensity p ps x) (Ioi (0 : ℝ))

def H3 : Prop := ∀ (a σ : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)), IntegrableOn (gammaIntegrand a p ps) (Ioi (0 : ℝ))

def H4 : Prop := ∀ (a σ : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)), (∫ x in Ioi (0 : ℝ), Real.log (1+a*x) * logDensity p ps x) =
        (∫ t in Ioi (0 : ℝ), gammaIntegrand a p ps t) ∧ (∀ ε T : ℝ, 0 < ε → ε ≤ T →
        let error := (∫ x in Ioi (0 : ℝ), Real.log (1+a*x) * logDensity p ps x) -
          (∫ t in Ioc ε T, gammaIntegrand a p ps t)
        0 ≤ error ∧ error ≤ ε * (a / σ * gammaProduct (-σ) p ps) +
          Real.exp (-T) / T * gammaProduct 0 p ps)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_190560.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_190560_R1
