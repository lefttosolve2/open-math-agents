import OMAStatements.S_mo_447765

-- Reduction mo-447765.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_447765_R1

open OMA.S_mo_447765

def H1 : Prop := (∀ (W E : Type*) [Fintype W] [Fintype E] [DecidableEq E]
      (endpoints : W → E) (p r : W → ℝ), (∀ w, 0 ≤ p w) → (∀ w, 0 < r w) →
      (∀ e, 0 < endpointMass endpoints r e) →
      let η := endpointMass endpoints p
      let q := liftEndpoint endpoints r η
      (∀ e, endpointMass endpoints q e = η e) ∧ (∀ w, 0 ≤ q w) ∧
        relativeEntropy p r = relativeEntropy η (endpointMass endpoints r) +
          relativeEntropy p q ∧ 0 ≤ relativeEntropy p q)

def H2 : Prop := (∀ (E : Type*) [Fintype E] [Nonempty E] (cost p : E → ℝ) (ε : ℝ), 0 < ε →
      (∑ e, p e * cost e) + ε * (∑ e, p e * Real.log (p e)) =
        ε * relativeEntropy p (gibbsMass cost ε)
          - (ε * Real.log (gibbsNormalizer cost ε)) * (∑ e, p e))

def H3 : Prop := (∀ (p eps t x : ℝ), 1 < p → 0 < t →
      powerKernel p eps t x = powerKernel p eps 1 (x/powerScale p t))

def H4 : Prop := (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) (p : ℝ),
      1 < p → MemLp X 2 μ → MemLp Y 2 μ → (X ⟂ᵢ[μ] Y) → 0 < Var[X; μ] →
      μ.map X = μ.map Y → μ.map (X+Y) = μ.map (fun ω => powerScale p 2 * X ω) → p=2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_447765.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_447765_R1
