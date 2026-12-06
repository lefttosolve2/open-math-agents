import OMAStatements.S_mo_230665

-- Reduction mo-230665.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_230665_R1

open OMA.S_mo_230665

def H1 : Prop := (∀ (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X],
    let q := Quotient.mk (MulAction.orbitRel G X)
    (∀ U, IsOpen U ↔ IsOpen (q ⁻¹' U)) ∧ IsOpenMap q)

def H2 : Prop := (∀ b, Topology.IsOpenEmbedding (sheet b))

def H3 : Prop := (∀ p, ∃ b, p ∈ Set.range (sheet b))

def H4 : Prop := (∀ a b : Bool, ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ ∀ x y, sheet a x = sheet b y → f x = y) ∧ ¬ T2Space Line

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_230665.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_230665_R1
