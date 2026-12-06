import OMAStatements.S_mo_46708

-- Reduction mo-46708.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_46708_R1

open OMA.S_mo_46708

def H1 : Prop := (∀ f : GraphParameter, HasUniformEdgeModel f ↔
      ∃ q : ℕ, f 1 ⊥ = (q : ℝ) ∧ 0 ≤ f 4 (SimpleGraph.cycleGraph 4) ∧
        ∀ N : ℕ, ∃ W : Fin q → Fin q → ℝ,
          (∀ i j, W i j = W j i ∧
            |W i j| ≤ Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))) ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ N →
            |spinValue W G - f n G| ≤ 1 / ((N : ℝ) + 1))

def H2 : Prop := (∀ (n q : ℕ) (v : ℝ) (G : SimpleGraph (Fin n)),
      randomCluster (q : ℝ) v n G =
        spinValue (fun i j : Fin q => 1 + (if i = j then v else 0)) G)

def H3 : Prop := (∀ q v : ℝ, HasUniformEdgeModel (randomCluster q v) ↔ ∃ m : ℕ, q = (m : ℝ))

def H4 : Prop := (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ),
      matchingSpinValue G w = matchingValue G w)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_46708.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_46708_R1
