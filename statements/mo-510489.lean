import Mathlib

namespace OMA.S_mo_510489

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Interval := Set.Icc (0 : ℝ) 1

/-- The open arc of a crosscut runs inside the domain and both endpoints
lie on its frontier. -/
def IsCrosscut (U : Set Plane) (γ : Interval → Plane) : Prop :=
  Continuous γ ∧ Function.Injective γ ∧
    γ ⟨0, by simp⟩ ∈ frontier U ∧ γ ⟨1, by simp⟩ ∈ frontier U ∧
    ∀ t : Interval, 0 < t.val → t.val < 1 → γ t ∈ U

/-- A simply connected planar domain can be divided by pairwise disjoint
crosscuts into quasiconvex connected components, with a universal constant.
The path bound uses a constant-speed parametrization on the unit interval.
Source: https://mathoverflow.net/questions/510489 -/
theorem main :
    ∃ C : NNReal, ∀ (U : Set Plane), IsOpen U → SimplyConnectedSpace U →
      ∃ cuts : Set (Interval → Plane),
        (∀ γ ∈ cuts, IsCrosscut U γ) ∧
        cuts.Pairwise (fun γ δ => Disjoint (Set.range γ) (Set.range δ)) ∧
        let remainder := U \ (⋃ γ ∈ cuts, Set.range γ)
        ∀ z ∈ remainder, ∀ x ∈ connectedComponentIn remainder z,
          ∀ y ∈ connectedComponentIn remainder z,
            ∃ γ : Interval → Plane,
              γ ⟨0, by simp⟩ = x ∧ γ ⟨1, by simp⟩ = y ∧
              Set.range γ ⊆ connectedComponentIn remainder z ∧
              LipschitzWith (C * nndist x y) γ := by
  sorry

end OMA.S_mo_510489
