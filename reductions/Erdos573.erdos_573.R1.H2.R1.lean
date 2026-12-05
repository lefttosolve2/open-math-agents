import OMAReductions.R_Erdos573_erdos_573_R1

-- Reduction Erdos573.erdos_573.R1.H2.R1 of step Erdos573.erdos_573.R1.H2
-- Credit: @jarrettbranch

namespace OMA.R_Erdos573_erdos_573_R1_H2_R1

open Filter SimpleGraph
open scoped Classical


/-- The C4,C5-free upper estimate, in the weaker eventual form needed here. -/
def H1 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
  (Erdos573.cycleExtremalNumber {4, 5} n : ℝ) ≤ (1 + η) * (((n : ℝ) / 2) ^ (3 / 2 : ℝ))

/-- The remaining graphs retain a five-cycle after every deletion within the budget. -/
def H2 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
  ∀ G : SimpleGraph (Fin n), (∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G) →
    ¬ (∃ B : SimpleGraph (Fin n), B ≤ G ∧ (∀ k ∈ ({4, 5} : Set ℕ), (cycleGraph k).Free B) ∧ (G.edgeFinset.card : ℝ) ≤ (B.edgeFinset.card : ℝ) + η * (((n : ℝ) / 2) ^ (3 / 2 : ℝ))) → (G.edgeFinset.card : ℝ) ≤ (1 + 2 * η) * (((n : ℝ) / 2) ^ (3 / 2 : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos573_erdos_573_R1.H2 := by
  classical
  intro h₁ h₂ ε hε
  have hη : 0 < ε / 2 := half_pos hε
  filter_upwards [h₁ _ hη, h₂ _ hη] with n hsmall hfar
  change (Erdos573.cycleExtremalNumber {3, 4} n : ℝ) ≤ (1 + ε) * (((n : ℝ) / 2) ^ (3 / 2 : ℝ))
  have hs : 0 ≤ (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  apply (Nat.le_floor_iff (by positivity)).1
  apply Finset.sup_le
  intro G hG
  have hfree := (Finset.mem_filter.mp hG).2
  apply Nat.le_floor
  by_cases hn : (∃ B : SimpleGraph (Fin n), B ≤ G ∧ (∀ k ∈ ({4, 5} : Set ℕ), (cycleGraph k).Free B) ∧ (G.edgeFinset.card : ℝ) ≤ (B.edgeFinset.card : ℝ) + (ε / 2) * (((n : ℝ) / 2) ^ (3 / 2 : ℝ)))
  · obtain ⟨B, _, hB, hcount⟩ := hn
    have hb : B.edgeFinset.card ≤ Erdos573.cycleExtremalNumber {4, 5} n :=
      Finset.le_sup (f := fun G : SimpleGraph (Fin n) => G.edgeFinset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩)
    have hb' : (B.edgeFinset.card : ℝ) ≤ _ := Nat.cast_le.mpr hb
    linarith [hb'.trans hsmall]
  · linarith [hfar G hfree hn]

end OMA.R_Erdos573_erdos_573_R1_H2_R1

