import OMAStatements.S_mo_219302

-- Reduction mo-219302.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_219302_R1

open OMA.S_mo_219302

def H1 : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g D δ Δ : ℕ), Even g → HasGirth G g → HasDiameter G D →
    δ = G.minDegree → Δ = G.maxDegree →
    nEven g δ ≤ Fintype.card V

def H2 : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g D δ Δ : ℕ), Fintype.card V ≤ nEven (2*D) Δ

def H3 : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g D δ Δ : ℕ), g ≤ 2*D

def H4 : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g D δ Δ : ℕ), (Fintype.card V = nEven g δ ↔ Fintype.card V = nEven (2*D) Δ) ∧ (Fintype.card V = nEven (2*D) Δ ↔ g = 2*D)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_219302.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_219302_R1
