import Mathlib

/-!
# Exact set cover for the portions of segments covered by disks

Ajdin Halilovic, https://mathoverflow.net/questions/339758.
Group the points on the given segments by the disks containing them. Each realized
nonempty pattern contributes one set-cover constraint. This preserves the entire
covered portion of every segment, including isolated points of tangency.
-/

namespace OMA.S_mo_339758

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def coveredPortion {ι σ : Type} (segments : Finset σ) (a b : σ → Plane)
    (center : ι → Plane) (radius : ι → ℝ) (chosen : Finset ι) : Set Plane :=
  {x | (∃ s ∈ segments, x ∈ segment ℝ (a s) (b s)) ∧
    ∃ i ∈ chosen, x ∈ Metric.closedBall (center i) (radius i)}

noncomputable def diskPattern {ι : Type} (disks : Finset ι)
    (center : ι → Plane) (radius : ι → ℝ) (x : Plane) : Finset ι := by
  classical
  exact disks.filter fun i => x ∈ Metric.closedBall (center i) (radius i)

noncomputable def coverRows {ι σ : Type} (segments : Finset σ) (a b : σ → Plane)
    (disks : Finset ι) (center : ι → Plane) (radius : ι → ℝ) : Finset (Finset ι) := by
  classical
  exact disks.powerset.filter fun row =>
    row.Nonempty ∧ ∃ s ∈ segments, ∃ x ∈ segment ℝ (a s) (b s),
      row = diskPattern disks center radius x

def hitsRows {ι : Type} (rows : Finset (Finset ι)) (chosen : Finset ι) : Prop :=
  ∀ row ∈ rows, ∃ i ∈ row, i ∈ chosen

theorem main : ∀ {ι σ : Type} (segments : Finset σ) (a b : σ → Plane)
    (disks : Finset ι) (center : ι → Plane) (radius : ι → ℝ),
    let rows := coverRows segments a b disks center radius
    let covered := coveredPortion segments a b center radius
    (∀ chosen ⊆ disks, covered chosen = covered disks ↔ hitsRows rows chosen) ∧
    ∃ chosen ⊆ disks, hitsRows rows chosen ∧
      ∀ other ⊆ disks, covered other = covered disks → chosen.card ≤ other.card := by
  sorry

end OMA.S_mo_339758
