import OMAStatements.S_mo_476147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476147.main := by
  intro k hk ⟨e⟩
  have hcv : IsPreconnected (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := (convex_closedBall _ _).isPreconnected
  have hu : IsPreconnected (Set.univ : Set ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)) := by
    have : PreconnectedSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := Subtype.preconnectedSpace hcv
    exact isPreconnected_univ
  have hs := (hu.image e.symm e.symm.continuous.continuousOn).subsingleton
  let i : Fin k := ⟨0, hk⟩
  let v : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1
  have h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by simp
  have hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by simp [v]
  have := e.symm.injective (hs ⟨_, trivial, rfl⟩ ⟨⟨v, hv⟩, trivial, rfl⟩ : e.symm ⟨0, h0⟩ = e.symm ⟨v, hv⟩)
  have h2 := congrArg (fun x => (x.1 : EuclideanSpace ℝ (Fin k)) i) this
  simp [v] at h2
