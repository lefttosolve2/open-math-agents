import OMAStatements.S_mo_382719

-- Reduction mo-382719.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_382719_R1

open OMA.S_mo_382719

def H1 : Prop := ∀ (n d m t : ℕ) (μ : I n → V d), m≤n+1 → 0<t →
    (∃! A, Nearest (fun i => ‖μ i‖) m A)

def H2 : Prop := ∀ (n d m t : ℕ) (μ : I n → V d), ∀ A, Nearest (fun i => ‖μ i‖) m A →
      gaussianRisk μ A m t = ∑ q ∈ cuts A m t, mass (fun i => radiusLaw (μ i)) q.1 q.2

def H3 : Prop := ∀ (n d m t : ℕ) (μ : I n → V d), (∀ r : ℝ, gaussianRisk μ A m t ≤
        subsetBound (fun i => radiusLaw (μ i)) A ((t+1)/2) (Ioi r) +
        subsetBound (fun i => radiusLaw (μ i)) Aᶜ ((t+1)/2) (Iic r))

def H4 : Prop := ∀ (n d m t : ℕ) (μ : I n → V d), ∀ (r : ℝ) (G H : Finset (I n)), G ⊆ A → H ⊆ Aᶜ →
        (t+1)/2 ≤ G.card → (t+1)/2 ≤ H.card →
        (∏ i ∈ G, radiusLaw (μ i) (Ioi r)) * (∏ i ∈ H, radiusLaw (μ i) (Iic r)) ≤
          gaussianRisk μ A m t

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_382719.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_382719_R1
