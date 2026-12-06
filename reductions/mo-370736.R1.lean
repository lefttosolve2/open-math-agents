import OMAStatements.S_mo_370736

-- Reduction mo-370736.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_370736_R1

open OMA.S_mo_370736

def H1 : Prop := (∀ (ι : Type) [Fintype ι] (n m : ℕ) (p : ι → Point n) (D : ℝ),
      0 < D → (∀ i j, dist (p i) (p j) ≤ D) →
      ((distanceGraph (scale D⁻¹ p) 1).Colorable m ↔ smallerParts p D m))

def H2 : Prop := (∀ (ι : Type) (n : ℕ) (p : ι → Point n),
      (∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)) →
      (∀ i j, i ≠ j → Disjoint (ball (p i) 1) (ball (p j) 1)) ∧
      ballGraph p = distanceGraph p 2)

def H3 : Prop := (∀ (ι : Type) (n : ℕ) (p : ι → Point n) (a b : ℝ), 0 < a → a < b →
      (∀ i j, i ≠ j → dist (p i) (p j) = a ∨ dist (p i) (p j) = b) →
      (∀ i j, i ≠ j → 2 ≤ dist (scale (2 / a) p i) (scale (2 / a) p j)) ∧
      ballGraph (scale (2 / a) p) = (distanceGraph p b)ᶜ)

def H4 : Prop := (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ (p : Fin n → Point n) (a b : ℝ), 0 < a ∧ a < b ∧
        ∀ i j, i ≠ j → dist (p i) (p j) = if G.Adj i j then a else b) ∧ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k r s : ℝ),
      0 < n → r ≠ s →
      G.adjMatrix ℝ * allOnes n = k • allOnes n →
      allOnes n * G.adjMatrix ℝ = k • allOnes n →
      G.adjMatrix ℝ * G.adjMatrix ℝ =
        (r + s) • G.adjMatrix ℝ - (r * s) • (1 : Square n) +
          (((k - r) * (k - s)) / n) • allOnes n →
      let P := projection G k r s
      Pᵀ = P ∧ P * P = P ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => P.col i))) = P.rank ∧
      ∀ i j, i ≠ j →
        dist (gramColumns P i) (gramColumns P j) ^ 2 =
          2 * (-s - (if G.Adj i j then 1 else 0)) / (r - s))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_370736.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_370736_R1
