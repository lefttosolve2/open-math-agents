import OMAReductions.R_Erdos102_erdos_102_R2

-- Reduction Erdos102.erdos_102.R2.H2.R1 of step Erdos102.erdos_102.R2.H2
-- Credit: @para1lel

/-! A noncollinear triangle with four-rich sides uses at least nine distinct points.
Selecting one triple on each rich line and applying graph triangle removal gives
cubic supersaturation of such triangles. The remaining question concerns only
configurations with a positive density of these noncollinear triples. -/

open EuclideanGeometry Filter Finset
open scoped Classical

namespace OMA.R_Erdos102_erdos_102_R2_H2_R1

/-- Four-rich lines at quadratic density yield rich-sided triangles at cubic density. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℝ², Erdos102.Admissible c n P → δ * (n : ℝ)^3 ≤
      (((univ : Finset ↥P).powersetCard 3).filter fun t =>
        (¬ ∃ L : AffineSubspace ℝ ℝ², IsLine L ∧ ∀ x : ↥P, x ∈ t → x.val ∈ L) ∧
        ∀ x : ↥P, x ∈ t → ∀ y : ↥P, y ∈ t → x ≠ y → 3 < Erdos102.pointsOn P (line[ℝ,x.val,y.val])).card

/-- Cubic density of noncollinear rich-sided triangles forces arbitrarily long lines. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ², P.card = n →
    δ * (n : ℝ)^3 ≤
      (((univ : Finset ↥P).powersetCard 3).filter fun t =>
        (¬ ∃ L : AffineSubspace ℝ ℝ², IsLine L ∧ ∀ x : ↥P, x ∈ t → x.val ∈ L) ∧
        ∀ x : ↥P, x ∈ t → ∀ y : ↥P, y ∈ t → x ≠ y → 3 < Erdos102.pointsOn P (line[ℝ,x.val,y.val])).card →
    ∃ L, IsLine L ∧ M ≤ Erdos102.pointsOn P L

theorem main : H1 → H2 → OMA.R_Erdos102_erdos_102_R2.H2 := by
  intro h1 h2 k M
  obtain ⟨δ,hδ,hs⟩ := h1 (1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [hs,h2 δ hδ M] with n hn hg
  exact (Erdos102.le_h_iff _ n M).mpr fun P hp => hg P hp.1 (hn P hp)

end OMA.R_Erdos102_erdos_102_R2_H2_R1
