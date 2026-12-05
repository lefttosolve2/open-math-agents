import OMAStatements.S_opg_seymours_self_minor_conjecture

-- Reduction opg-seymours-self-minor-conjecture.R4 of Seymour's self-minor conjecture
-- Credit: @para1lel
-- Georgakopoulos, arXiv:2510.19285, Lemma 6.1 supplies the marked comparison on paper.

namespace OMA.R_opg_seymours_self_minor_conjecture_R4

open OMA.S_opg_seymours_self_minor_conjecture

/-- Fixed graph, arbitrary finite complements of the marked sets. -/
def H1 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    (∃ (k : ℕ) (I : Type) (T : SimpleGraph I) (bag : I → Finset V), T.IsTree ∧
      (∀ t, (bag t).card ≤ k+1) ∧ (∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
      ∀ v, (T.induce {t | v ∈ bag t}).Connected) →
    ∀ s : ℕ → Finset V, ∃ i j, i < j ∧ ∃ B, IsSelfMinorModel G B ∧
      ∀ v, v ∉ s i → ∃ x ∈ B v, x ∉ s j

/-- A marked comparison property forces a defect in an unmarked self-model. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    (∀ s : ℕ → Finset V, ∃ i j, i < j ∧ ∃ B, IsSelfMinorModel G B ∧
      ∀ v, v ∉ s i → ∃ x ∈ B v, x ∉ s j) →
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Graphs admitting no finite-width tree decomposition. -/
def H3 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    (¬∃ (k : ℕ) (I : Type) (T : SimpleGraph I) (bag : I → Finset V), T.IsTree ∧
      (∀ t, (bag t).card ≤ k+1) ∧ (∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
      ∀ v, (T.induce {t | v ∈ bag t}).Connected) →
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  intro h₁ h₂ h₃ V _ _ G
  by_cases h : ∃ (k : ℕ) (I : Type) (T : SimpleGraph I) (bag : I → Finset V), T.IsTree ∧
      (∀ t, (bag t).card ≤ k+1) ∧ (∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
      ∀ v, (T.induce {t | v ∈ bag t}).Connected
  · exact h₂ V G (h₁ V G h)
  · exact h₃ V G h

end OMA.R_opg_seymours_self_minor_conjecture_R4
